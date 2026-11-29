import Mathlib

/-!
# Transferring a shell to an interval of integers

This is the random affine-line argument of Section 3 of Elsholtz, Hunter,
Proske and Sauermann (arXiv:2406.12290). The proof applies to any probability
group with the stated measure preservation properties. The conclusion uses
Mathlib's maximum size of a three-term-progression-free subset of an interval.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Erdos142Profile

/-- If all midpoint triples in a measurable shell have endpoint differences in
a sufficiently small set, an affine orbit yields the stated integer bound. -/
theorem affine_orbit_bound {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (N : ℕ) {S W : Set G}
    (hs : MeasurableSet S) (hw : MeasurableSet W)
    (translation : ∀ t : G, MeasurePreserving (fun a : G ↦ a+t) μ μ)
    (dilation : ∀ d ∈ Finset.Icc 1 N, MeasurePreserving (fun b : G ↦ d • b) μ μ)
    (small : (N : ℝ≥0∞) * μ W < 1)
    (chords : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → x-z ∈ W) :
    (N : ℝ≥0∞) * μ S ≤ (rothNumberNat N : ℝ≥0∞) := by
  classical
  let bad (d : ℕ) := (fun b : G ↦ d • b) ⁻¹' W
  have sum_bad : (∑ d ∈ Finset.Icc 1 N, μ (bad d)) = (N : ℝ≥0∞)*μ W := by
    calc
      _ = ∑ _d ∈ Finset.Icc 1 N, μ W :=
        Finset.sum_congr rfl (fun d hd ↦ (dilation d hd).measure_preimage hw.nullMeasurableSet)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  have small_union : μ (⋃ d ∈ Finset.Icc 1 N, bad d) < 1 :=
    ((measure_biUnion_finset_le (μ := μ) _ _).trans_eq sum_bad).trans_lt small
  obtain ⟨b,hb⟩ : ∃ b : G, b ∉ ⋃ d ∈ Finset.Icc 1 N, bad d := by
    by_contra! h
    have heq : (⋃ d ∈ Finset.Icc 1 N, bad d) = univ := eq_univ_of_forall h
    rw [heq, measure_univ] at small_union
    exact lt_irrefl _ small_union
  have avoid (d : ℕ) (hd : d ∈ Finset.Icc 1 N) : d • b ∉ W := by
    intro h
    exact hb (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)
  let visit (i : ℕ) : Set G := (fun a : G ↦ a + i • b) ⁻¹' S
  let hits (a : G) := (Finset.range N).filter (fun i ↦ a ∈ visit i)
  have cardinal (a : G) : (hits a).card ≤ rothNumberNat N := by
    have free : ThreeAPFree (hits a : Set ℕ) := by
      rw [threeAPFree_iff_eq_right]
      intro x hx y hy z hz hmid
      have hit {i : ℕ} (hi : i ∈ hits a) : i < N ∧ a+i • b ∈ S :=
        ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      have forbidden {p q : ℕ} (hp : p ∈ hits a) (hq : q ∈ hits a) (hqp : q < p)
          (heq : p+q = y+y) : False := by
        have hsum : p • b + q • b = y • b + y • b := by
          rw [← add_nsmul, ← add_nsmul, heq]
        have hc := chords _ (hit hp).2 _ (hit hy).2 _ (hit hq).2 (by abel_nf; grind)
        have diff : (a+p • b)-(a+q • b) = (p-q) • b := by
          rw [sub_nsmul b hqp.le]
          abel
        rw [diff] at hc
        exact avoid (p-q) (Finset.mem_Icc.mpr ⟨by omega, by have := (hit hp).1; omega⟩) hc
      rcases lt_trichotomy x z with lt | eq | gt
      · exact False.elim (forbidden hz hx lt (by omega))
      · exact eq
      · exact False.elim (forbidden hx hz gt hmid)
    exact free.le_rothNumberNat (hits a) (fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1) rfl
  have visits_meas (i : ℕ) : MeasurableSet (visit i) := (translation (i • b)).measurable hs
  have visits_mass (i : ℕ) : μ (visit i) = μ S :=
    (translation (i • b)).measure_preimage hs.nullMeasurableSet
  calc
    (N : ℝ≥0∞)*μ S = ∑ i ∈ Finset.range N, μ (visit i) := by simp [visits_mass, nsmul_eq_mul]
    _ = ∫⁻ a, (∑ i ∈ Finset.range N, (visit i).indicator (fun _ ↦ (1:ℝ≥0∞)) a) ∂μ := by
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (visits_meas i))]
      apply Finset.sum_congr rfl
      intro i _
      exact (lintegral_indicator_one (μ := μ) (visits_meas i)).symm
    _ ≤ ∫⁻ _a, (rothNumberNat N : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro a
      simpa only [indicator_apply, Finset.sum_boole, Nat.cast_le] using
        (show ((hits a).card : ℝ≥0∞) ≤ (rothNumberNat N : ℝ≥0∞) by exact_mod_cast cardinal a)
    _ = _ := by simp

end Erdos142Profile
