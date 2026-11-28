import OMAStatements.S_oeis_a250364

/-!
# The six-position arrays of OEIS A250364

At most one value can occupy four of the six positions. A fiber of size c
contributes C(c,4) - 4 C(c,5) + 10 C(c,6) to the indicator of this event.
For a fixed subset of r equal positions of span d, the common entry has
max(0,n+1-d) choices and the other six minus r entries are free.
-/

namespace OMA.A250364

open Finset OMA.S_oeis_a250364

private abbrev Index := Fin 6
private abbrev Arrays (n : ℕ) := Index → Fin (n + 1)

private def fiber {n : ℕ} (y : Arrays n) (v : ℕ) : Finset Index :=
  univ.filter fun i => value y i = v

/-- Counts pairs consisting of an array and a choice of k positions with a common value. -/
private def moment (n k : ℕ) : ℤ :=
  ∑ y : Arrays n, ∑ v ∈ range (n+7), ((fiber y v).card.choose k : ℤ)

private theorem fiber_cap {n : ℕ} (y : Arrays n) (v : ℕ) : (fiber y v).card ≤ 6 := by
  simpa using (fiber y v).card_le_univ

private theorem unique_large {n u v : ℕ} (y : Arrays n)
    (hu : 4 ≤ (fiber y u).card) (hv : 4 ≤ (fiber y v).card) : u = v := by
  by_contra h
  have hd : Disjoint (fiber y u) (fiber y v) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hc := (fiber y u ∪ fiber y v).card_le_univ
  rw [card_union_of_disjoint hd] at hc
  change (fiber y u).card + (fiber y v).card ≤ 6 at hc
  omega

private theorem good_indicator {n : ℕ} (y : Arrays n) :
    (if AtMostThrice y then (1 : ℤ) else 0) =
      1 - ∑ v ∈ range (n+7), (if 4 ≤ (fiber y v).card then (1 : ℤ) else 0) := by
  by_cases hg : AtMostThrice y
  · rw [if_pos hg, sum_eq_zero, sub_zero]
    intro v _
    apply if_neg
    intro h
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (fiber y v).card by omega)
    have hv := (mem_filter.mp hi).2
    have h3 : (fiber y (value y i)).card ≤ 3 := hg i
    rw [hv] at h3
    omega
  · rw [if_neg hg]
    change ¬ ∀ i, (fiber y (value y i)).card ≤ 3 at hg
    push Not at hg
    obtain ⟨i, hi⟩ := hg
    have hin : value y i ∈ range (n+7) := by
      simp only [mem_range, value]
      have := i.isLt
      have := (y i).isLt
      omega
    rw [sum_eq_single (value y i), if_pos (by omega), sub_self]
    · intro v _ hv
      exact if_neg (fun h => hv (unique_large y h hi))
    · exact fun h => False.elim (h hin)

private theorem multiplicities (m : ℕ) (h : m ≤ 6) :
    (if 4 ≤ m then (1 : ℤ) else 0) =
      (m.choose 4 : ℤ) - 4 * (m.choose 5 : ℤ) + 10 * (m.choose 6 : ℤ) := by
  interval_cases m <;> decide

private theorem count_from_moments (n : ℕ) :
    (a n : ℤ) = ((n : ℤ)+1)^6 - moment n 4 + 4 * moment n 5 - 10 * moment n 6 := by
  have hc : (a n : ℤ) = ∑ y : Arrays n, (if AtMostThrice y then (1 : ℤ) else 0) := by
    simp only [a, sum_boole]
  rw [hc]
  simp_rw [good_indicator, multiplicities _ (fiber_cap _ _)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, moment]
  ring

private def eligible (n v : ℕ) (s : Finset Index) : Prop :=
  ∀ i ∈ s, i.val + 1 ≤ v ∧ v ≤ i.val + 1 + n

private instance (n v : ℕ) (s : Finset Index) : Decidable (eligible n v s) := by
  unfold eligible
  infer_instance

private def choices (n v : ℕ) (s : Finset Index) (i : Index) : Finset (Fin (n+1)) :=
  if i ∈ s then univ.filter (fun z => i.val + 1 + z.val = v) else univ

private theorem card_choices (n v : ℕ) (i : Index) (h : i.val + 1 ≤ v ∧ v ≤ i.val + 1 + n) :
    ((univ : Finset (Fin (n+1))).filter fun z => i.val + 1 + z.val = v).card = 1 := by
  let t : Fin (n+1) := ⟨v - (i.val+1), by omega⟩
  have e : (univ.filter fun z : Fin (n+1) => i.val + 1 + z.val = v) = {t} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, t]
    omega
  rw [e, card_singleton]

/-- Fixing the entries on a subset leaves every other position free. -/
private theorem ways (n v : ℕ) (s : Finset Index) :
    (∑ y : Arrays n, if s ⊆ fiber y v then (1 : ℤ) else 0) =
      if eligible n v s then ((n : ℤ) + 1)^(6-s.card) else 0 := by
  rw [sum_boole]
  have e : (univ.filter fun y : Arrays n => s ⊆ fiber y v) =
      Fintype.piFinset (choices n v s) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simpa [choices, hi, value] using (mem_filter.mp (h hi)).2
      · simp [choices, hi]
    · intro h i hi
      apply mem_filter.mpr
      exact ⟨mem_univ i, by simpa [choices, hi, value] using h i⟩
  rw [e, Fintype.card_piFinset]
  by_cases h : eligible n v s
  · rw [if_pos h]
    have hprod : ∀ i : Index, (choices n v s i).card = if i ∈ sᶜ then n+1 else 1 := by
      intro i
      by_cases hi : i ∈ s
      · simpa [choices, hi] using card_choices n v i (h i hi)
      · simp [choices, hi]
    simp_rw [hprod]
    rw [Fintype.prod_ite_mem]
    simp [card_compl]
  · rw [if_neg h]
    unfold eligible at h
    push Not at h
    obtain ⟨i, hi, hbad⟩ := h
    have hz : choices n v s i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      simp only [choices, hi, if_true, mem_filter, mem_univ, true_and] at hz
      have := z.isLt
      omega
    rw [prod_eq_zero (mem_univ i) (by rw [hz, card_empty]), Nat.cast_zero]

private def masks (k : ℕ) : Finset (Finset Index) :=
  (univ : Finset Index).powersetCard k

private theorem fiber_choose {n : ℕ} (y : Arrays n) (v k : ℕ) :
    ((fiber y v).card.choose k : ℤ) =
      ∑ s ∈ masks k, if s ⊆ fiber y v then (1 : ℤ) else 0 := by
  have e : (masks k).filter (fun s => s ⊆ fiber y v) = (fiber y v).powersetCard k := by
    ext s
    simp [masks, mem_powersetCard, and_comm]
  rw [sum_boole, e, card_powersetCard]

private def high (s : Finset Index) : ℕ := s.sup fun i => i.val + 1
private def low (s : Finset Index) : ℕ := 7 - s.sup (fun i => 6 - i.val)

private theorem extremes : ∀ s : Finset Index, s.Nonempty →
    low s ≤ 6 ∧ high s ≤ low s + 5 ∧
    (∀ i ∈ s, low s ≤ i.val+1 ∧ i.val+1 ≤ high s) ∧
    (∃ i ∈ s, i.val+1 = low s) ∧ (∃ i ∈ s, i.val+1 = high s) := by decide

/-- Intersect the value intervals of the selected positions. -/
private theorem choices_over_values (n : ℕ) (s : Finset Index) (hs : s.Nonempty) :
    (∑ v ∈ range (n+7), if eligible n v s then ((n : ℤ)+1)^(6-s.card) else 0) =
      ((low s+n+1-high s : ℕ) : ℤ) * ((n : ℤ)+1)^(6-s.card) := by
  obtain ⟨hlow, _, hall, ⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩ := extremes s hs
  have he (v : ℕ) : eligible n v s ↔ high s ≤ v ∧ v ≤ low s+n := by
    constructor
    · intro h
      have := h i hi
      have := h j hj
      omega
    · intro h i hi
      have := hall i hi
      omega
  have hset : (range (n+7)).filter (fun v => eligible n v s) = Icc (high s) (low s+n) := by
    ext v
    simp only [mem_filter, mem_range, he, mem_Icc]
    omega
  rw [← sum_filter, hset, sum_const, Nat.card_Icc, nsmul_eq_mul]

private theorem moment_formula (n k : ℕ) (hk : 0 < k) :
    moment n k = ∑ s ∈ masks k,
      ((low s+n+1-high s : ℕ) : ℤ) * ((n : ℤ)+1)^(6-k) := by
  unfold moment
  simp_rw [fiber_choose]
  calc
    _ = ∑ y : Arrays n, ∑ s ∈ masks k, ∑ v ∈ range (n+7),
        if s ⊆ fiber y v then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro y _
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have hsk := (mem_powersetCard.mp hs).2
      rw [sum_comm]
      simp_rw [ways]
      rw [choices_over_values n s (card_pos.mp (by omega)), hsk]

private def offset (s : Finset Index) : ℤ := (low s : ℤ)+1-(high s : ℤ)

private theorem moment_large (n k : ℕ) (hn : 4 ≤ n) (hk : 0 < k) :
    moment n k = (((masks k).card : ℤ) * n + ∑ s ∈ masks k, offset s) *
      ((n : ℤ)+1)^(6-k) := by
  rw [moment_formula n k hk, ← sum_mul]
  congr 1
  have h (s) (hs : s ∈ masks k) :
      ((low s+n+1-high s : ℕ) : ℤ) = (n : ℤ) + offset s := by
    have hc := (mem_powersetCard.mp hs).2
    have hb := (extremes s (card_pos.mp (by omega))).2.1
    rw [Nat.cast_sub (by omega)]
    push_cast
    unfold offset
    ring
  rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- The size and total span correction for subsets of sizes four, five and six. -/
private theorem mask_totals :
    (masks 4).card = 15 ∧ (masks 5).card = 6 ∧ (masks 6).card = 1 ∧
    (∑ s ∈ masks 4, offset s) = -48 ∧ (∑ s ∈ masks 5, offset s) = -22 ∧
    (∑ s ∈ masks 6, offset s) = -4 := by decide

theorem count_large (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = (n : ℤ)^6 + 6*(n:ℤ)^5 + 15*(n:ℤ)^4 + 5*(n:ℤ)^3 +
      57*(n:ℤ)^2 + 13*(n:ℤ) + 1 := by
  obtain ⟨h4,h5,h6,t4,t5,t6⟩ := mask_totals
  rw [count_from_moments, moment_large n 4 hn (by decide), moment_large n 5 hn (by decide),
    moment_large n 6 hn (by decide), h4,h5,h6,t4,t5,t6]
  norm_num
  ring

theorem count_small : (a 1 : ℤ) = 64 ∧ (a 2 : ℤ) = 729 ∧ (a 3 : ℤ) = 4048 := by
  simp only [count_from_moments, moment_formula _ 4 (by decide),
    moment_formula _ 5 (by decide), moment_formula _ 6 (by decide)]
  decide

end OMA.A250364


namespace OMA.A250364

open OMA.S_oeis_a250364

def polynomial (x : ℤ) : ℤ :=
  x ^ 6 + 6 * x ^ 5 + 15 * x ^ 4 + 5 * x ^ 3 + 57 * x ^ 2 + 13 * x + 1

def expected (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 64 else if n = 2 then 729
  else if n = 3 then 4048 else polynomial n

private theorem seventh_difference (n : ℕ) (hn : 10 < n) :
    expected n = 7 * expected (n-1) - 21 * expected (n-2) + 35 * expected (n-3) -
      35 * expected (n-4) + 21 * expected (n-5) - 7 * expected (n-6) + expected (n-7) := by
  simp (disch := omega) only [expected, if_neg, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
  unfold polynomial
  ring

private theorem series :
    (PowerSeries.mk fun n => (expected n : ℚ)) * (1 - PowerSeries.X) ^ 7 =
      PowerSeries.X * (64 + 281 * PowerSeries.X + 289 * PowerSeries.X ^ 2 +
        98 * PowerSeries.X ^ 3 + 44 * PowerSeries.X ^ 4 + 57 * PowerSeries.X ^ 5 -
        405 * PowerSeries.X ^ 6 + 482 * PowerSeries.X ^ 7 - 232 * PowerSeries.X ^ 8 +
        42 * PowerSeries.X ^ 9) := by
  let X : PowerSeries ℚ := PowerSeries.X
  let F : PowerSeries ℚ := PowerSeries.mk fun n => (expected n : ℚ)
  change F * (1-X)^7 = X * _
  have den : F * (1-X)^7 = F - (7 : ℤ) • (F * X^1) + (21 : ℤ) • (F * X^2) -
      (35 : ℤ) • (F * X^3) + (35 : ℤ) • (F * X^4) - (21 : ℤ) • (F * X^5) +
      (7 : ℤ) • (F * X^6) - F * X^7 := by simp [zsmul_eq_mul]; ring
  have num : X * (64 + 281*X + 289*X^2 + 98*X^3 + 44*X^4 + 57*X^5 -
      405*X^6 + 482*X^7 - 232*X^8 + 42*X^9) =
      (64 : ℤ) • X^1 + (281 : ℤ) • X^2 + (289 : ℤ) • X^3 + (98 : ℤ) • X^4 +
      (44 : ℤ) • X^5 + (57 : ℤ) • X^6 - (405 : ℤ) • X^7 + (482 : ℤ) • X^8 -
      (232 : ℤ) • X^9 + (42 : ℤ) • X^10 := by simp [zsmul_eq_mul]; ring
  rw [den, num]
  apply PowerSeries.ext
  intro n
  simp only [X, F, map_sub, map_add, map_zsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases hn : n ≤ 10
  · interval_cases n <;> norm_num [expected, polynomial, zsmul_eq_mul]
  · have h := seventh_difference n (by omega)
    simp (disch := omega) only [if_pos, if_neg, zsmul_eq_mul, Int.cast_ofNat, mul_zero,
      add_zero, sub_zero]
    have e : expected n - 7 * expected (n-1) + 21 * expected (n-2) -
      35 * expected (n-3) + 35 * expected (n-4) - 21 * expected (n-5) +
      7 * expected (n-6) - expected (n-7) = 0 := by linarith only [h]
    have eq := congrArg (fun z : ℤ => (z : ℚ)) e
    push_cast at eq
    exact eq

theorem fromCounts (hc : ∀ n : ℕ, 0 < n → (a n : ℤ) = expected n) :
    type_of% @OMA.S_oeis_a250364.main := by
  constructor
  · have hf : (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
        fun n => (expected n : ℚ) := by
      funext n
      by_cases hz : n = 0
      · subst n; norm_num [expected]
      · rw [if_neg hz]
        exact_mod_cast hc n (by omega)
    rw [hf]
    exact series
  · intro n hn
    simpa (disch := omega) only [hc] using seventh_difference n hn

end OMA.A250364


theorem OMA.solution : type_of% @OMA.S_oeis_a250364.main := by
  apply OMA.A250364.fromCounts
  intro n hn
  obtain ⟨h1, h2, h3⟩ := OMA.A250364.count_small
  by_cases h : 4 ≤ n
  · simpa (disch := omega) only [OMA.A250364.expected, if_neg, OMA.A250364.polynomial] using
      OMA.A250364.count_large n h
  · interval_cases n <;> simp_all [OMA.A250364.expected]
