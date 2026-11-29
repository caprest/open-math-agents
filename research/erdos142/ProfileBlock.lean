import Mathlib

/-!
# A two-level torus block for three-term progressions

The first torus coordinate is height. A low horizontal fiber consists of one arc
centered at zero. A high fiber consists of two arcs centered at ±1/4. The real
coordinate `v` is the signed displacement from the center of the chosen arc.
The profile widths are `lowWidth` and `highWidth`. All arcs have open ends.
-/

noncomputable section
namespace Erdos142Profile

inductive Sheet | low | minus | plus
  deriving DecidableEq

def tag : Sheet → ℤ
  | .low => 0
  | .minus => -1
  | .plus => 1

structure Point where
  t : ℝ
  sheet : Sheet
  v : ℝ

def u (p : Point) : ℝ := (tag p.sheet : ℝ) / 4 + p.v

def lowWidth (t : ℝ) := min (1/2) (1/10 + 6/5*t)
def highWidth (s : ℝ) := min (1/2) (min (2/5 + 12/5*s) (4/5 - 12/5*s))

def InBlock (δ : ℝ) (p : Point) : Prop :=
  if p.sheet = .low then
    0 < p.t ∧ p.t < 1/2 ∧ 2*|p.v| < lowWidth p.t
  else
    1/2 + δ < p.t ∧ p.t < 5/6 ∧ 4*|p.v| < highWidth (p.t - 1/2)

def Mid (x y z : Point) : Prop :=
  (∃ j : ℤ, 2*y.t = x.t + z.t + j) ∧
  (∃ n : ℤ, 2*u y = u x + u z + n)

private lemma low {δ : ℝ} {p : Point} (h : InBlock δ p) (hl : p.sheet = .low) :
    0 < p.t ∧ p.t < 1/2 ∧ |p.v| < 1/4 ∧ 2*|p.v| < 1/10 + 6/5*p.t := by
  simp only [InBlock, if_pos hl, lowWidth, lt_min_iff] at h
  exact ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩

private lemma high {δ : ℝ} {p : Point} (h : InBlock δ p) (hh : p.sheet ≠ .low) :
    1/2 + δ < p.t ∧ p.t < 5/6 ∧ |p.v| < 1/8 ∧
    4*|p.v| < 2/5 + 12/5*(p.t-1/2) ∧ 4*|p.v| < 4/5 - 12/5*(p.t-1/2) := by
  simp only [InBlock, if_neg hh, highWidth, lt_min_iff] at h
  exact ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩

private lemma ranges {δ : ℝ} (hd : 0 < δ) {p : Point} (hp : InBlock δ p) :
    0 < p.t ∧ p.t < 5/6 ∧ |p.v| < 1/4 ∧ |u p| < 1/2 := by
  unfold u
  cases hs : p.sheet with
  | low =>
    obtain ⟨ht, ht', hv, _⟩ := low hp hs
    simp only [tag, Int.cast_zero, zero_div, zero_add]
    exact ⟨ht, by linarith, hv, by linarith⟩
  | minus =>
    obtain ⟨ht, ht', hv, _⟩ := high hp (by simp [hs])
    have v := abs_lt.mp hv
    refine ⟨by linarith, ht', by linarith, abs_lt.mpr ?_⟩
    norm_num [tag]
    constructor <;> linarith [v.1, v.2]
  | plus =>
    obtain ⟨ht, ht', hv, _⟩ := high hp (by simp [hs])
    have v := abs_lt.mp hv
    refine ⟨by linarith, ht', by linarith, abs_lt.mpr ?_⟩
    norm_num [tag]
    constructor <;> linarith [v.1, v.2]

private def carry (n : ℤ) (x y z : Point) : ℤ :=
  4*n - 2*tag y.sheet + tag x.sheet + tag z.sheet

private lemma carry_eq {n : ℤ} {x y z : Point} (hn : 2*u y = u x + u z + n) :
    (carry n x y z : ℝ) = 4*(2*y.v-x.v-z.v) := by
  unfold carry u at *
  push_cast
  linarith

private lemma carry_abs {n : ℤ} {x y z : Point} {B : ℕ}
    (hn : 2*u y = u x + u z + n) (h : 4*(2*|y.v|+|x.v|+|z.v|) < B) :
    |carry n x y z| < (B : ℤ) := by
  have r : |(carry n x y z : ℝ)| < (B : ℝ) := by
    rw [carry_eq hn, abs_lt]
    constructor <;> linarith [le_abs_self y.v, neg_le_abs y.v, le_abs_self x.v,
      neg_le_abs x.v, le_abs_self z.v, neg_le_abs z.v]
  exact_mod_cast r

private lemma swapMid {x y z : Point} (hm : Mid x y z) : Mid z y x := by
  simpa only [Mid, add_comm (u z) (u x), add_comm z.t x.t] using hm

private lemma high_sheets {s : Sheet} (h : s ≠ .low) : s = .minus ∨ s = .plus := by
  cases s <;> simp_all

private lemma forbid_mixed {δ : ℝ} {x y z : Point}
    (hx : InBlock δ x) (hy : InBlock δ y) (hz : InBlock δ z)
    (sx : x.sheet = .low) (sy : y.sheet ≠ .low) (sz : z.sheet ≠ .low)
    (hm : Mid x y z) (up : 2*y.t = x.t + z.t + 1) : False := by
  obtain ⟨n, hn⟩ := hm.2
  have h := carry_abs (B := 1) hn (by
    norm_num
    linarith [(low hx sx).2.2.2, (high hy sy).2.2.2.2, (high hz sz).2.2.2.1])
  have bounds := abs_lt.mp h
  rcases high_sheets sy with ey | ey <;> rcases high_sheets sz with ez | ez <;>
    simp only [carry, sx, ey, ez, tag] at bounds <;> omega

/-- A torus midpoint can never lie half a turn above the ordinary height midpoint. -/
theorem height_no_upward {δ : ℝ} {x y z : Point} (hd : 0 < δ)
    (hx : InBlock δ x) (hy : InBlock δ y) (hz : InBlock δ z) (hm : Mid x y z) :
    2*y.t ≤ x.t + z.t := by
  obtain ⟨j, hj⟩ := hm.1
  by_contra! hup
  have jp : (0 : ℝ) < (j : ℝ) := by linarith
  have jb : (j : ℝ) < 2 := by linarith [(ranges hd hy).2.1, (ranges hd hx).1, (ranges hd hz).1]
  have jp' : (0 : ℤ) < j := by exact_mod_cast jp
  have jb' : j < 2 := by exact_mod_cast jb
  have jo : j = 1 := by omega
  rw [jo, Int.cast_one] at hj
  have sy : y.sheet ≠ .low := by
    intro hs
    linarith [(low hy hs).2.1, (ranges hd hx).1, (ranges hd hz).1]
  by_cases sx : x.sheet = .low
  · by_cases sz : z.sheet = .low
    · obtain ⟨n, hn⟩ := hm.2
      have h := carry_abs (B := 2) hn (by
        norm_num
        linarith [(low hx sx).2.2.2, (low hz sz).2.2.2, (high hy sy).2.2.2.2])
      have bounds := abs_lt.mp h
      rcases high_sheets sy with ey | ey <;> simp only [carry, sx, ey, sz, tag] at bounds <;> omega
    · exact forbid_mixed hx hy hz sx sy sz hm hj
  · by_cases sz : z.sheet = .low
    · exact forbid_mixed hz hy hx sz sy sx (swapMid hm) (by linarith)
    · linarith [(high hx sx).1, (high hz sz).1, (ranges hd hy).2.1]

private lemma align {δ : ℝ} {x y z : Point}
    (hx : InBlock δ x) (hy : InBlock δ y) (hz : InBlock δ z) (hm : Mid x y z)
    (same : (x.sheet = .low ∧ y.sheet = .low ∧ z.sheet = .low) ∨
      (x.sheet ≠ .low ∧ y.sheet ≠ .low ∧ z.sheet ≠ .low)) :
    x.sheet = z.sheet ∧ 2*y.v = x.v + z.v := by
  obtain ⟨n, hn⟩ := hm.2
  have hc := carry_eq hn
  rcases same with ⟨sx, sy, sz⟩ | ⟨sx, sy, sz⟩
  · have h := carry_abs (B := 4) hn (by
      norm_num
      linarith [(low hx sx).2.2.1, (low hy sy).2.2.1, (low hz sz).2.2.1])
    have bounds := abs_lt.mp h
    have c : carry n x y z = 0 := by
      simp only [carry, sx, sy, sz, tag] at *
      omega
    rw [c, Int.cast_zero] at hc
    exact ⟨sx.trans sz.symm, by linarith⟩
  · have h := carry_abs (B := 2) hn (by
      norm_num
      linarith [(high hx sx).2.2.1, (high hy sy).2.2.1, (high hz sz).2.2.1])
    have bounds := abs_lt.mp h
    have tags : x.sheet = z.sheet ∧ carry n x y z = 0 := by
      rcases high_sheets sx with ex | ex <;> rcases high_sheets sy with ey | ey <;>
        rcases high_sheets sz with ez | ez <;> simp [carry, ex, ey, ez, tag] at bounds ⊢ <;> omega
    rw [tags.2, Int.cast_zero] at hc
    exact ⟨tags.1, by linarith⟩

def energy (K : ℝ) (p : Point) := 3*K*p.t^2 + 2*p.v^2
def cost (K : ℝ) (x z : Point) := (1+K)*(x.t-z.t)^2 + (u x-u z)^2

/-- The shell potential controls an ellipse of endpoint displacements. Both
coordinates on the right are genuine representatives of their torus coordinates. -/
theorem midpoint_cost {δ K : ℝ} {x y z : Point} (hd : 0 < δ)
    (hK : 8 ≤ K) (hscale : 8 ≤ K*δ^2)
    (hx : InBlock δ x) (hy : InBlock δ y) (hz : InBlock δ z) (hm : Mid x y z) :
    cost K x z ≤ energy K x + energy K z - 2*energy K y := by
  have hypos := (ranges hd hy).1
  have top := height_no_upward hd hx hy hz hm
  let D := x.t^2 + z.t^2 - 2*y.t^2
  have hD : (x.t-z.t)^2 ≤ 2*D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr top) (show 0 ≤ x.t+z.t+2*y.t by linarith)]
  have hD0 : 0 ≤ D := by nlinarith [sq_nonneg (x.t-z.t)]
  have saved : K*(x.t-z.t)^2 ≤ 2*K*D := by
    nlinarith only [mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr hD)]
  have base : (x.t-z.t)^2 + (u x-u z)^2 ≤ K*D + 2*(x.v^2+z.v^2-2*y.v^2) := by
    by_cases bad : 4 ≤ K*D
    · obtain ⟨xt, xt', _, xu⟩ := ranges hd hx
      obtain ⟨zt, zt', _, zu⟩ := ranges hd hz
      have yv := abs_lt.mp (ranges hd hy).2.2.1
      have xuv := abs_lt.mp xu
      have zuv := abs_lt.mp zu
      have sqb {a : ℝ} (l : -1 ≤ a) (u' : a ≤ 1) : a^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr u') (show 0 ≤ 1+a by linarith)]
      have vsmall : y.v ^ 2 ≤ 1/16 := by
        nlinarith [mul_nonneg (show 0 ≤ 1/4-y.v by linarith [yv.2])
          (show 0 ≤ 1/4+y.v by linarith [yv.1])]
      linarith [sqb (a := x.t-z.t) (by linarith) (by linarith),
        sqb (a := u x-u z) (by linarith [xuv.1, zuv.2]) (by linarith [xuv.2, zuv.1]),
        sq_nonneg x.v, sq_nonneg z.v]
    · have sameHeight : 2*y.t = x.t+z.t := by
        obtain ⟨j, hj⟩ := hm.1
        by_contra hn
        have hj' : (j : ℝ) < 0 := by grind
        have jn : j < 0 := by exact_mod_cast hj'
        have j1 : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        have strong : 1/2 ≤ D := by
          dsimp [D]
          nlinarith [sq_nonneg (x.t-z.t), mul_nonneg
            (show 0 ≤ x.t+z.t-2*y.t-1 by linarith)
            (show 0 ≤ x.t+z.t+2*y.t+1 by linarith)]
        nlinarith only [lt_of_not_ge bad, mul_nonneg (sub_nonneg.mpr hK) hD0, strong]
      have close : |x.t-z.t| < δ := by
        by_contra! hn
        have sq := pow_le_pow_left₀ hd.le hn 2
        rw [sq_abs] at sq
        nlinarith only [lt_of_not_ge bad, hscale, saved,
          mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr sq)]
      have dist := abs_lt.mp close
      have bands : (x.sheet = .low ∧ y.sheet = .low ∧ z.sheet = .low) ∨
          (x.sheet ≠ .low ∧ y.sheet ≠ .low ∧ z.sheet ≠ .low) := by
        by_cases sx : x.sheet = .low
        · have sz : z.sheet = .low := by
            by_contra hn
            linarith [(high hz hn).1, (low hx sx).2.1, dist.1]
          have sy : y.sheet = .low := by
            by_contra hn
            linarith [(high hy hn).1, (low hx sx).2.1, (low hz sz).2.1]
          exact Or.inl ⟨sx, sy, sz⟩
        · have sz : z.sheet ≠ .low := by
            intro hzlow
            linarith [(high hx sx).1, (low hz hzlow).2.1, dist.2]
          have sy : y.sheet ≠ .low := by
            intro hylow
            linarith [(low hy hylow).2.1, (high hx sx).1, (high hz sz).1]
          exact Or.inr ⟨sx, sy, sz⟩
      obtain ⟨sheets, hv⟩ := align hx hy hz hm bands
      have du : u x-u z = x.v-z.v := by simp [u, sheets]
      rw [du]
      rw [show y.v = (x.v+z.v)/2 by linarith]
      nlinarith only [hD, mul_nonneg (show 0 ≤ K-2 by linarith) hD0]
  unfold cost energy
  dsimp only [D] at base saved
  linarith

theorem shell_cost {m : ℕ} {δ K t w : ℝ} {x y z : Fin m → Point}
    (hd : 0 < δ) (hK : 8 ≤ K) (hs : 8 ≤ K*δ^2)
    (hx : ∀ i, InBlock δ (x i)) (hy : ∀ i, InBlock δ (y i)) (hz : ∀ i, InBlock δ (z i))
    (hm : ∀ i, Mid (x i) (y i) (z i))
    (lx : ∑ i, energy K (x i) < t+w) (ly : t ≤ ∑ i, energy K (y i))
    (lz : ∑ i, energy K (z i) < t+w) :
    ∑ i, cost K (x i) (z i) < 2*w := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ midpoint_cost hd hK hs (hx i) (hy i) (hz i) (hm i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith


private lemma integral_affine (a b c d : ℝ) :
    (∫ t in a..b, c + d*t) = c*(b-a) + d*(b^2-a^2)/2 := by
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => c) (g := fun t : ℝ => d*t)
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  change (∫ _ : ℝ in a..b, c) + (∫ x : ℝ in a..b, d*x) = _
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul d (fun x : ℝ => x), integral_id]
  simp only [smul_eq_mul]
  ring

/-- Exact integrated length of the untrimmed fibers. A high fiber contains two
disjoint arcs, each of length half its profile value. -/
theorem profile_area :
    (∫ t in (0:ℝ)..(1/2), lowWidth t) + (∫ s in (0:ℝ)..(1/3), highWidth s) = 71/240 := by
  have lc : Continuous lowWidth := by unfold lowWidth; fun_prop
  have hc : Continuous highWidth := by unfold highWidth; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (lc.intervalIntegrable 0 (1/3))
    (lc.intervalIntegrable (1/3) (1/2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/8))
    (hc.intervalIntegrable (1/8) (1/3)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/24))
    (hc.intervalIntegrable (1/24) (1/8))]
  have low₁ : Set.EqOn lowWidth (fun t => 1/10+6/5*t) (Set.uIcc (0:ℝ) (1/3)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    exact min_eq_right (by linarith [ht.2])
  have low₂ : Set.EqOn lowWidth (fun _ => 1/2) (Set.uIcc (1/3:ℝ) (1/2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    exact min_eq_left (by linarith [ht.1])
  have high₁ : Set.EqOn highWidth (fun s => 2/5 + 12/5*s) (Set.uIcc (0:ℝ) (1/24)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    unfold highWidth
    rw [min_eq_left (a := 2/5+12/5*t) (by linarith [ht.2]), min_eq_right (by linarith [ht.2])]
  have high₂ : Set.EqOn highWidth (fun _ => 1/2) (Set.uIcc (1/24:ℝ) (1/8)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    exact min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2]))
  have high₃ : Set.EqOn highWidth (fun s => 4/5 + (-12/5)*s) (Set.uIcc (1/8:ℝ) (1/3)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    unfold highWidth
    rw [min_eq_right (a := 2/5+12/5*t) (by linarith [ht.1]), min_eq_right (by linarith [ht.1])]
    ring
  rw [intervalIntegral.integral_congr low₁, intervalIntegral.integral_congr low₂,
    intervalIntegral.integral_congr high₁, intervalIntegral.integral_congr high₂,
    intervalIntegral.integral_congr high₃, integral_affine, integral_affine, integral_affine]
  norm_num [intervalIntegral.integral_const]

open MeasureTheory Set

private lemma continuous_lowWidth : Continuous lowWidth := by unfold lowWidth; fun_prop
private lemma continuous_highWidth : Continuous highWidth := by unfold highWidth; fun_prop

private def arc (c : ℝ) (width : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun t ↦ c - width t / 2) (fun t ↦ c + width t / 2) (Ioo a b)

private lemma arc_mem {c a b : ℝ} {width : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ arc c width a b ↔ (a < p.1 ∧ p.1 < b) ∧ |p.2 - c| < width p.1 / 2 := by
  change _ ∧ (_ ∧ _) ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨h, l, r⟩ <;> exact ⟨h, by linarith, by linarith⟩

private lemma measurable_arc {c a b : ℝ} {width : ℝ → ℝ} (hc : Continuous width) :
    MeasurableSet (arc c width a b) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

private lemma arc_volume {c a b : ℝ} {width : ℝ → ℝ} (hab : a ≤ b) (hc : Continuous width)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ width t) :
    volume (arc c width a b) = ENNReal.ofReal (∫ t in a..b, width t) := by
  change (volume.prod volume) (regionBetween _ _ _) = _
  have integr {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f (Ioo a b) volume :=
    h.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [volume_regionBetween_eq_integral (integr (by fun_prop)) (integr (by fun_prop))
    measurableSet_Ioo (fun t ht ↦ by linarith [hp t ht])]
  congr 1
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  simp only [Pi.sub_apply]
  ring

private def lowArc := arc 0 lowWidth 0 (1/2)
private def upperArc (c δ : ℝ) := arc c (fun t ↦ highWidth (t-1/2)/2) (1/2+δ) (5/6)

/-- The region in the signed fundamental domain of the torus. -/
def seed (δ : ℝ) := lowArc ∪ (upperArc (-1/4) δ ∪ upperArc (1/4) δ)

theorem measurable_seed (δ : ℝ) : MeasurableSet (seed δ) := by
  have hh : Continuous (fun t : ℝ ↦ highWidth (t-1/2)/2) :=
    (continuous_highWidth.comp (continuous_id.sub continuous_const)).div_const _
  exact (measurable_arc continuous_lowWidth).union ((measurable_arc hh).union (measurable_arc hh))

theorem mem_seed_iff {δ t h : ℝ} :
    (t,h) ∈ seed δ ↔ ∃ x : Point, InBlock δ x ∧ x.t = t ∧ u x = h := by
  change _ ∨ _ ∨ _ ↔ _
  simp only [lowArc, upperArc, arc_mem, sub_zero]
  constructor
  · rintro (⟨⟨a,b⟩,v⟩ | ⟨⟨a,b⟩,v⟩ | ⟨⟨a,b⟩,v⟩)
    · refine ⟨⟨t,.low,h⟩, ?_, rfl, ?_⟩
      · simpa only [InBlock, if_true] using ⟨a,b,(by linarith : 2*|h| < lowWidth t)⟩
      · simp [u, tag]
    · refine ⟨⟨t,.minus,h-(-1/4)⟩, ?_, rfl, ?_⟩
      · simp only [InBlock, reduceCtorEq, if_false]
        exact ⟨a,b,by linarith⟩
      · simp [u, tag]
    · refine ⟨⟨t,.plus,h-1/4⟩, ?_, rfl, ?_⟩
      · simp only [InBlock, reduceCtorEq, if_false]
        exact ⟨a,b,by linarith⟩
      · simp [u, tag]
  · rintro ⟨⟨t',sh,v⟩, hp, rfl, rfl⟩
    cases sh with
    | low =>
      left
      simp only [InBlock, if_true] at hp
      simpa only [u, tag, Int.cast_zero, zero_div, zero_add] using
        ⟨⟨hp.1,hp.2.1⟩, (by linarith [hp.2.2] : |v| < lowWidth t'/2)⟩
    | minus =>
      right; left
      simp only [InBlock, reduceCtorEq, if_false] at hp
      have hv : |v| < highWidth (t'-1/2)/2/2 := by linarith [hp.2.2]
      convert And.intro (And.intro hp.1 hp.2.1) hv using 1
      simp [u,tag]
    | plus =>
      right; right
      simp only [InBlock, reduceCtorEq, if_false] at hp
      have hv : |v| < highWidth (t'-1/2)/2/2 := by linarith [hp.2.2]
      convert And.intro (And.intro hp.1 hp.2.1) hv using 1
      simp [u,tag]

private lemma high_nonneg {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/3) : 0 ≤ highWidth s := by
  unfold highWidth
  exact le_min (by norm_num) (le_min (by linarith) (by linarith))

/-- Actual planar Lebesgue measure, with the trim needed for a bounded potential. -/
theorem seed_volume {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/3) :
    volume (seed δ) = ENNReal.ofReal
      ((∫ t in (0:ℝ)..(1/2), lowWidth t) + ∫ s in δ..(1/3), highWidth s) := by
  have hlow := arc_volume (c := 0) (a := 0) (b := 1/2) (by norm_num) continuous_lowWidth
    (fun t ht ↦ le_min (by norm_num) (by linarith [ht.1]))
  have hab : 1/2+δ ≤ 5/6 := by linarith
  have hh : Continuous (fun t : ℝ ↦ highWidth (t-1/2)/2) :=
    (continuous_highWidth.comp (continuous_id.sub continuous_const)).div_const _
  have hhigh (c : ℝ) : volume (upperArc c δ) = ENNReal.ofReal ((∫ s in δ..(1/3), highWidth s)/2) := by
    rw [upperArc, arc_volume hab hh (fun t ht ↦ by
      exact div_nonneg (high_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num))]
    congr 1
    rw [intervalIntegral.integral_div 2 (fun t ↦ highWidth (t-1/2)),
      intervalIntegral.integral_comp_sub_right highWidth (1/2)]
    congr 2 <;> ring
  have d1 : Disjoint lowArc (upperArc (-1/4) δ ∪ upperArc (1/4) δ) := by
    rw [Set.disjoint_left]
    intro p hL hH
    have hL' := (arc_mem.mp hL).1.2
    rcases hH with hH | hH <;> linarith [(arc_mem.mp hH).1.1]
  have d2 : Disjoint (upperArc (-1/4) δ) (upperArc (1/4) δ) := by
    rw [Set.disjoint_left]
    intro p ha hb
    have va := abs_lt.mp (arc_mem.mp ha).2
    have vb := abs_lt.mp (arc_mem.mp hb).2
    have bound : highWidth (p.1-1/2) ≤ 1/2 := min_le_left _ _
    linarith [va.2, vb.1]
  have lp : 0 ≤ ∫ t in (0:ℝ)..(1/2), lowWidth t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht ↦ le_min (by norm_num) (by linarith [ht.1]))
  have hp : 0 ≤ ∫ s in δ..(1/3), highWidth s :=
    intervalIntegral.integral_nonneg h1 (fun t ht ↦ high_nonneg (h0.trans ht.1) ht.2)
  rw [seed, measure_union d1 ((measurable_arc hh).union (measurable_arc hh)),
    measure_union d2 (measurable_arc hh), hhigh, hhigh]
  change volume (arc 0 lowWidth 0 (1/2)) + _ = _
  rw [hlow, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add lp (by positivity)]
  congr 1
  ring

theorem seed_volume_lower {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/3) :
    ENNReal.ofReal (71/240 - δ/2) ≤ volume (seed δ) := by
  rw [seed_volume h0 h1]
  apply ENNReal.ofReal_le_ofReal
  have hm := intervalIntegral.integral_mono_on (μ := volume) h0 (continuous_highWidth.intervalIntegrable 0 δ)
    (g := fun _ : ℝ ↦ (1/2 : ℝ)) (continuous_const.intervalIntegrable _ _)
    (fun s _ ↦ (min_le_left _ _ : highWidth s ≤ 1/2))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_highWidth.intervalIntegrable 0 δ) (continuous_highWidth.intervalIntegrable δ (1/3))
  linarith [profile_area]


/-- Potential evaluated directly on real representatives in the signed fundamental domain. -/
def potential (K : ℝ) (p : ℝ × ℝ) :=
  3*K*p.1^2 + 2*(if p.1 < 1/2 then p.2 else if p.2 < 0 then p.2+1/4 else p.2-1/4)^2

theorem measurable_potential (K : ℝ) : Measurable (potential K) := by
  unfold potential
  have h : Measurable fun p : ℝ × ℝ ↦
      if p.1 < 1/2 then p.2 else if p.2 < 0 then p.2+1/4 else p.2-1/4 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_snd
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
        (measurable_snd.add measurable_const) (measurable_snd.sub measurable_const))
  fun_prop

private lemma potential_rep {δ K : ℝ} (hd : 0 < δ) {p : Point} (hp : InBlock δ p) :
    potential K (p.t, u p) = energy K p := by
  cases h : p.sheet with
  | low =>
    have ht := (low hp h).2.1
    simp only [potential, energy, if_pos ht, u, h, tag, Int.cast_zero, zero_div, zero_add]
  | minus =>
    obtain ⟨ht, _, hv, _⟩ := high hp (by simp [h])
    have ht' : ¬ p.t < 1/2 := by linarith
    have hu : u p < 0 := by
      unfold u
      rw [h]
      norm_num [tag]
      linarith [(abs_lt.mp hv).2]
    simp only [potential, energy, if_neg ht', if_pos hu]
    simp only [u, h, tag]
    push_cast
    ring
  | plus =>
    obtain ⟨ht, _, hv, _⟩ := high hp (by simp [h])
    have ht' : ¬ p.t < 1/2 := by linarith
    have hu : ¬ u p < 0 := by
      unfold u
      rw [h]
      norm_num [tag]
      linarith [(abs_lt.mp hv).1]
    simp only [potential, energy, if_neg ht', if_neg hu]
    simp only [u, h, tag, Int.cast_one]
    ring

theorem seed_potential_bounds {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) {p : ℝ × ℝ}
    (hp : p ∈ seed δ) : 0 ≤ potential K p ∧ potential K p ≤ 3*K := by
  obtain ⟨x,hx,ht,hu⟩ := mem_seed_iff.mp hp
  rw [show p = (x.t, u x) by ext <;> simp_all, potential_rep hd hx]
  obtain ⟨l,r,v,_⟩ := ranges hd hx
  have hv := abs_lt.mp v
  have sqt : x.t^2 ≤ (5/6:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 5/6-x.t by linarith) (show 0 ≤ 5/6+x.t by linarith)]
  have sqv : x.v^2 ≤ 1/16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-x.v by linarith [hv.2]) (show 0 ≤ 1/4+x.v by linarith [hv.1])]
  unfold energy
  constructor
  · positivity
  · nlinarith [mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr sqt)]

/-- The midpoint inequality on the measurable planar set itself. Integer carries
in both coordinates encode precisely equality modulo one on the torus. -/
theorem seed_midpoint {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) (hs : 8 ≤ K*δ^2)
    {x y z : ℝ × ℝ} (hx : x ∈ seed δ) (hy : y ∈ seed δ) (hz : z ∈ seed δ)
    (h₁ : ∃ j : ℤ, 2*y.1 = x.1 + z.1 + j) (h₂ : ∃ n : ℤ, 2*y.2 = x.2 + z.2 + n) :
    (1+K)*(x.1-z.1)^2 + (x.2-z.2)^2 ≤ potential K x + potential K z - 2*potential K y := by
  obtain ⟨a,ha,at',au⟩ := mem_seed_iff.mp hx
  obtain ⟨b,hb,bt,bu⟩ := mem_seed_iff.mp hy
  obtain ⟨c,hc,ct,cu⟩ := mem_seed_iff.mp hz
  have xa : x = (a.t,u a) := Prod.ext at'.symm au.symm
  have yb : y = (b.t,u b) := Prod.ext bt.symm bu.symm
  have zc : z = (c.t,u c) := Prod.ext ct.symm cu.symm
  rw [xa, yb, zc, potential_rep hd ha, potential_rep hd hb, potential_rep hd hc]
  apply midpoint_cost hd hK hs ha hb hc
  exact ⟨by simpa [at',bt,ct] using h₁, by simpa [au,bu,cu] using h₂⟩


/-- A single strictly trimmed block already exceeds the older limiting area. -/
theorem fixed_seed_improves :
    ENNReal.ofReal (7/24) < volume (seed (1/240)) := by
  calc
    _ < ENNReal.ofReal (71/240 - (1/240)/2) := by
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ ≤ _ := seed_volume_lower (by norm_num) (by norm_num)

/-- A convex kink placed halfway between the two height bands. -/
def hinge (δ t : ℝ) : ℝ := max 0 (t - (1/2 + δ/2))

private lemma hinge_jensen {δ a b c : ℝ} (h : 2*b ≤ a+c) :
    0 ≤ hinge δ a + hinge δ c - 2*hinge δ b := by
  unfold hinge
  rcases le_total (b-(1/2+δ/2)) 0 with hb | hb
  · rw [max_eq_left hb]
    linarith [le_max_left 0 (a-(1/2+δ/2)), le_max_left 0 (c-(1/2+δ/2))]
  · rw [max_eq_right hb]
    linarith [le_max_right 0 (a-(1/2+δ/2)), le_max_right 0 (c-(1/2+δ/2))]

private lemma hinge_cross {δ a b c : ℝ} (hd : 0 ≤ δ) (ha : a ≤ 1/2)
    (hc : 1/2+δ ≤ c) (h : 2*b = a+c) :
    δ/2 ≤ hinge δ a + hinge δ c - 2*hinge δ b := by
  unfold hinge
  rw [max_eq_left (show a-(1/2+δ/2) ≤ 0 by linarith),
    max_eq_right (show 0 ≤ c-(1/2+δ/2) by linarith)]
  rcases le_total (b-(1/2+δ/2)) 0 with hb | hb
  · rw [max_eq_left hb]
    linarith
  · rw [max_eq_right hb]
    linarith

/-- The kink pays for a change of band with a coefficient linear in the inverse gap. -/
theorem hinge_midpoint_cost {δ K : ℝ} {x y z : Point} (hd : 0 < δ)
    (hK : 8 ≤ K) (hscale : 4 ≤ K*δ)
    (hx : InBlock δ x) (hy : InBlock δ y) (hz : InBlock δ z) (hm : Mid x y z) :
    cost K x z ≤ energy K x + energy K z - 2*energy K y +
      K*(hinge δ x.t + hinge δ z.t - 2*hinge δ y.t) := by
  have top := height_no_upward hd hx hy hz hm
  have ypos := (ranges hd hy).1
  let D := x.t^2 + z.t^2 - 2*y.t^2
  let J := hinge δ x.t + hinge δ z.t - 2*hinge δ y.t
  have hD : (x.t-z.t)^2 ≤ 2*D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr top) (show 0 ≤ x.t+z.t+2*y.t by linarith)]
  have dp : 0 ≤ D := by nlinarith [sq_nonneg (x.t-z.t)]
  have jp : 0 ≤ J := hinge_jensen top
  have kp : 0 ≤ K := by linarith
  have extra := mul_nonneg (show 0 ≤ K-2 by linarith) dp
  have kink := mul_nonneg kp jp
  have paid := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 1+K)
  have horizontal : (u x-u z)^2 ≤ (K-2)*D + K*J + 2*(x.v^2+z.v^2-2*y.v^2) := by
    by_cases enough : 2 ≤ (K-2)*D + K*J
    · have xu := abs_lt.mp (ranges hd hx).2.2.2
      have zu := abs_lt.mp (ranges hd hz).2.2.2
      have yv := abs_lt.mp (ranges hd hy).2.2.1
      have uv : (u x-u z)^2 ≤ 1 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1-(u x-u z) by linarith [xu.2,zu.1])
          (show 0 ≤ 1+(u x-u z) by linarith [xu.1,zu.2])]
      have vv : y.v^2 ≤ 1/16 := by
        nlinarith only [mul_nonneg (show 0 ≤ 1/4-y.v by linarith [yv.2])
          (show 0 ≤ 1/4+y.v by linarith [yv.1])]
      linarith [sq_nonneg x.v, sq_nonneg z.v]
    · have straight : 2*y.t = x.t+z.t := by
        obtain ⟨j, hj⟩ := hm.1
        by_contra h
        have jneg : (j : ℝ) < 0 := by grind
        have jneg' : j < 0 := by exact_mod_cast jneg
        have jle : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        have down : 1/2 ≤ D := by
          dsimp [D]
          nlinarith [sq_nonneg (x.t-z.t), mul_nonneg
            (show 0 ≤ x.t+z.t-2*y.t-1 by linarith)
            (show 0 ≤ x.t+z.t+2*y.t+1 by linarith)]
        nlinarith only [lt_of_not_ge enough, kink, mul_nonneg (sub_nonneg.mpr hK) dp, down]
      have small : J < δ/2 := by
        by_contra! h
        nlinarith only [lt_of_not_ge enough, extra, hscale, mul_le_mul_of_nonneg_left h kp]
      have same : (x.sheet = .low ∧ y.sheet = .low ∧ z.sheet = .low) ∨
          (x.sheet ≠ .low ∧ y.sheet ≠ .low ∧ z.sheet ≠ .low) := by
        by_cases sx : x.sheet = .low <;> by_cases sz : z.sheet = .low
        · left
          refine ⟨sx, ?_, sz⟩
          by_contra sy
          linarith [(low hx sx).2.1, (low hz sz).2.1, (high hy sy).1]
        · exact False.elim ((not_le_of_gt small)
            (hinge_cross hd.le (low hx sx).2.1.le (high hz sz).1.le straight))
        · have hc := hinge_cross hd.le (low hz sz).2.1.le (high hx sx).1.le
            (show 2*y.t = z.t+x.t by linarith)
          dsimp [J] at small
          linarith
        · right
          refine ⟨sx, ?_, sz⟩
          intro sy
          linarith [(high hx sx).1, (high hz sz).1, (low hy sy).2.1]
      obtain ⟨sheets, middle⟩ := align hx hy hz hm same
      have coords : u x-u z = x.v-z.v := by simp [u, sheets]
      rw [coords]
      nlinarith only [extra, kink, congrArg (fun a : ℝ ↦ a^2) middle]
  unfold cost energy
  dsimp [D,J] at horizontal paid
  linarith

def hingePotential (δ K : ℝ) (p : ℝ × ℝ) := potential K p + K*hinge δ p.1

theorem measurable_hingePotential (δ K : ℝ) : Measurable (hingePotential δ K) := by
  apply (measurable_potential K).add
  unfold hinge
  fun_prop

theorem seed_hinge_bounds {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) {p : ℝ × ℝ}
    (hp : p ∈ seed δ) : 0 ≤ hingePotential δ K p ∧ hingePotential δ K p ≤ 4*K := by
  obtain ⟨l,u'⟩ := seed_potential_bounds hd hK hp
  obtain ⟨x,hx,ht,_⟩ := mem_seed_iff.mp hp
  have xt := (ranges hd hx).2.1
  have term : hinge δ p.1 ≤ 1 := by
    unfold hinge
    exact max_le (by norm_num) (by linarith)
  have kp : 0 ≤ K := by linarith
  unfold hingePotential
  exact ⟨add_nonneg l (mul_nonneg kp (le_max_left _ _)),
    by linarith [mul_le_mul_of_nonneg_left term kp]⟩

/-- The physical torus coordinates satisfy the improved midpoint inequality. -/
theorem seed_hinge_midpoint {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) (hs : 4 ≤ K*δ)
    {x y z : ℝ × ℝ} (hx : x ∈ seed δ) (hy : y ∈ seed δ) (hz : z ∈ seed δ)
    (h₁ : ∃ j : ℤ, 2*y.1 = x.1 + z.1 + j) (h₂ : ∃ n : ℤ, 2*y.2 = x.2 + z.2 + n) :
    (1+K)*(x.1-z.1)^2 + (x.2-z.2)^2 ≤
      hingePotential δ K x + hingePotential δ K z - 2*hingePotential δ K y := by
  obtain ⟨a,ha,at',au⟩ := mem_seed_iff.mp hx
  obtain ⟨b,hb,bt,bu⟩ := mem_seed_iff.mp hy
  obtain ⟨c,hc,ct,cu⟩ := mem_seed_iff.mp hz
  have bound := hinge_midpoint_cost hd hK hs ha hb hc
    ⟨by simpa [at',bt,ct] using h₁, by simpa [au,bu,cu] using h₂⟩
  rw [show x = (a.t,u a) from Prod.ext at'.symm au.symm,
    show y = (b.t,u b) from Prod.ext bt.symm bu.symm,
    show z = (c.t,u c) from Prod.ext ct.symm cu.symm]
  simp only [hingePotential, potential_rep hd ha, potential_rep hd hb, potential_rep hd hc]
  unfold cost at bound
  linarith

/-- A single shell of the adjusted potential controls all endpoint coordinates. -/
theorem hinge_shell_cost {m : ℕ} {δ K t w : ℝ} {x y z : Fin m → ℝ × ℝ}
    (hd : 0 < δ) (hK : 8 ≤ K) (hs : 4 ≤ K*δ)
    (hx : ∀ i, x i ∈ seed δ) (hy : ∀ i, y i ∈ seed δ) (hz : ∀ i, z i ∈ seed δ)
    (h₁ : ∀ i, ∃ j : ℤ, 2*(y i).1 = (x i).1 + (z i).1 + j)
    (h₂ : ∀ i, ∃ n : ℤ, 2*(y i).2 = (x i).2 + (z i).2 + n)
    (lx : ∑ i, hingePotential δ K (x i) < t+w) (ly : t ≤ ∑ i, hingePotential δ K (y i))
    (lz : ∑ i, hingePotential δ K (z i) < t+w) :
    ∑ i, ((1+K)*((x i).1-(z i).1)^2 + ((x i).2-(z i).2)^2) < 2*w := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ seed_hinge_midpoint hd hK hs (hx i) (hy i) (hz i) (h₁ i) (h₂ i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h ⊢
  linarith

end Erdos142Profile
