/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierSubset
import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.TriangularInfLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Concrete clients and axiom guards for `TriangularFrontierSubset`

* The chain `sSup nondegenerate ≤ sSup finiteTriangular ≤ sSup regular ≤ 4`.
* One buyer with the point mass `δ₃`: `AP = AR = ENNReal.ofReal 3`, `OPT = 3` (attained by
  `sequentialPostedPrice 1 (fun _ => 3)`), `OPT / AR = 1`, and
  `1 ∈ finiteTriangularOptToARRatios`.
* One buyer with `δ₀`: a finite triangular law with `AR = 0`, so excluded from the ratio classes.
* `TRI(∞)` (`triangularInfLaw`) meets the law conditions of the regular class (a probability law
  on `[0, ∞)`, regular) but is not a finite triangular law.
* `AP ≤ AR` is applied to a measure of mass `2`: that comparison needs no probability hypothesis.
* Axiom guards for the exported theorems: `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierSubset

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.TriangularFrontier

/-! ### Subset inclusion chain -/

example : sSup nondegenerateTriangularOptToARRatios ≤ sSup finiteTriangularOptToARRatios ∧
    sSup finiteTriangularOptToARRatios ≤ sSup regularOptToARRatios ∧
    sSup regularOptToARRatios ≤ 4 :=
  ⟨sSup_nondegenerateTriangular_le_finite, sSup_finiteTriangularOptToARRatios_le_regular,
    sSup_regularOptToARRatios_le_four⟩

/-! ### Single-bidder Dirac product measure helper -/

private lemma pi_fin1_dirac (v : ℝ) :
    Measure.pi (fun _ : Fin 1 => Measure.dirac v) = Measure.dirac (fun _ : Fin 1 => v) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  change (if (fun _ : Fin 1 => v) ∈ univ.pi s then (1 : ℝ≥0∞) else 0) = Measure.dirac v (s 0)
  rw [Measure.dirac_apply' _ (hs 0), Set.indicator]
  simp only [mem_univ_pi, Fin.forall_fin_one, Pi.one_apply]

private lemma vickreyPrice_fin1 (b : Fin 1 → ℝ) : vickreyPrice b = 0 := by
  unfold vickreyPrice
  have hne : ¬ ((Finset.univ.erase (vickreyWinner b)).image b).Nonempty := by
    rintro ⟨y, hy⟩
    obtain ⟨j, hj, _⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_erase.1 hj).1 (Subsingleton.elim j _)
  rw [dite_eq_right hne]

/-! ### `δ₀`: a finite triangular law with `AR = 0`, excluded from the ratio classes -/

example : IsFiniteTriangularLaw (Measure.dirac (0 : ℝ)) ∧
    anonymousReserveBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 := by
  refine ⟨(IsFiniteTriangularLawWith.dirac le_rfl).isFiniteTriangularLaw,
    le_antisymm (iSup₂_le fun r hr => ?_) zero_le⟩
  unfold anonymousReserveRevenue
  rw [pi_fin1_dirac, lintegral_dirac]
  have hrec : reserveReceipt r (fun _ : Fin 1 => (0 : ℝ)) = 0 := by
    rw [reserveReceipt_eq, vickreyPrice_fin1]
    split_ifs with h
    · have hr0 : r = 0 := le_antisymm h (mem_Ici.1 hr)
      simp [hr0]
    · rfl
  rw [hrec, ENNReal.ofReal_zero]

/-! ### Exact evaluation at `δ₃`: `AP = AR = ofReal 3`, `OPT = 3`, `OPT / AR = 1` -/

private noncomputable abbrev ν₃ : Fin 1 → Measure ℝ := fun _ => Measure.dirac (3 : ℝ)

private lemma ν₃_ap_at (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi ν₃ = if p ≤ 3 then p else 0 := by
  rw [expectedAnonymousRevenue_eq, Finset.univ_unique, Finset.prod_singleton,
    ν₃, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  by_cases h : p ≤ 3
  · simp [Set.indicator, not_lt.2 h, h]
  · simp [Set.indicator, lt_of_not_ge h, h]

private lemma ν₃_ap_eq : anonymousPricingBenchmark ν₃ = ENNReal.ofReal 3 := by
  apply le_antisymm
  · refine iSup₂_le fun p _ => ENNReal.ofReal_le_ofReal ?_
    rw [ν₃_ap_at]
    split_ifs with h
    · exact h
    · norm_num
  · have h := ofReal_integral_anonymousReceipt_le_benchmark ν₃ (p := 3) (by norm_num)
    rw [ν₃_ap_at] at h
    simpa using h

private lemma ν₃_ar_eq : anonymousReserveBenchmark ν₃ = ENNReal.ofReal 3 := by
  apply le_antisymm
  · refine iSup₂_le fun r _ => ?_
    unfold anonymousReserveRevenue
    change (∫⁻ b, ENNReal.ofReal (reserveReceipt r b)
      ∂Measure.pi (fun _ : Fin 1 => Measure.dirac (3 : ℝ))) ≤ ENNReal.ofReal 3
    rw [pi_fin1_dirac, lintegral_dirac]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [reserveReceipt_eq, vickreyPrice_fin1]
    split_ifs with h
    · exact max_le h (by norm_num)
    · norm_num
  · rw [← ν₃_ap_eq]
    exact anonymousPricingBenchmark_le_anonymousReserveBenchmark ν₃

private lemma ν₃_opt_eq : optimalSupportRevenue ν₃ = 3 := by
  have h := optimalSupportRevenue_finiteTriangular_eq ν₃
    (v := fun _ => 3) (q := fun _ => 1)
    (fun _ => IsFiniteTriangularLawWith.dirac (by norm_num))
    (σ := 1) (fun _ _ _ => le_rfl)
  rw [h, sequentialPostedPriceRevenue_const ν₃ 1 3, ν₃_ap_at]
  norm_num

/-- At `δ₃`, `AP = AR = ofReal 3`, `OPT = 3`, `OPT / AR = 1`, and
`1 ∈ finiteTriangularOptToARRatios`. -/
example : anonymousPricingBenchmark ν₃ = ENNReal.ofReal 3 ∧
    anonymousReserveBenchmark ν₃ = ENNReal.ofReal 3 ∧
    optimalSupportRevenue ν₃ = 3 ∧
    optimalSupportRevenue ν₃ / (anonymousReserveBenchmark ν₃).toReal = 1 ∧
    (1 : ℝ) ∈ finiteTriangularOptToARRatios := by
  have hratio : optimalSupportRevenue ν₃ / (anonymousReserveBenchmark ν₃).toReal = 1 := by
    rw [ν₃_opt_eq, ν₃_ar_eq, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨ν₃_ap_eq, ν₃_ar_eq, ν₃_opt_eq, hratio,
    1, inferInstance, fun _ => ⟨Measure.dirac 3, inferInstance⟩,
    fun _ => (IsFiniteTriangularLawWith.dirac (by norm_num)).isFiniteTriangularLaw,
    ?_, hratio.symm⟩
  change 0 < anonymousReserveBenchmark ν₃
  rw [ν₃_ar_eq]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-! ### Boundary: `TRI(∞)` is a regular law but not a finite triangular law -/

example : IsProbabilityMeasure triangularInfLaw ∧ triangularInfLaw (Iio 0) = 0 ∧
    IsRegular triangularInfLaw ∧ ¬ IsFiniteTriangularLaw triangularInfLaw := by
  refine ⟨inferInstance, ?_, isRegular_triangularInfLaw, ?_⟩
  · have h := triangularInfLaw_real_Ici (p := 0) le_rfl
    have hI : triangularInfLaw.real (Ici 0) = 1 := by rw [h]; norm_num
    have hc : triangularInfLaw (Iio 0) = triangularInfLaw (Ici 0)ᶜ := by rw [compl_Ici]
    rw [hc, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hI
    rw [hI, tsub_self]
  · rintro ⟨v, q, h⟩
    have hv := h.v_nonneg
    have hsub : Ici (v + 1) ⊆ Ioi v := fun x hx => by
      simp only [mem_Ici] at hx; simp only [mem_Ioi]; linarith
    have hle : triangularInfLaw (Ici (v + 1)) = 0 := measure_mono_null hsub h.measure_Ioi_top
    have hpos := triangularInfLaw_real_Ici (p := v + 1) (by linarith)
    rw [measureReal_def, hle] at hpos
    simp at hpos
    have : (0 : ℝ) < 1 / (v + 1 + 1) := by positivity
    linarith

/-! ### Boundary: `AP ≤ AR` holds for measures that are not probability laws -/

example : anonymousPricingBenchmark (fun _ : Fin 1 => (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) ≤
    anonymousReserveBenchmark (fun _ : Fin 1 => (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
  anonymousPricingBenchmark_le_anonymousReserveBenchmark _

/-! ### Standard logical axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.optimalSupportRevenue_finiteTriangular_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimalSupportRevenue_finiteTriangular_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.expectedAnonymousRevenue_mem_optimalSupportRevenueSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expectedAnonymousRevenue_mem_optimalSupportRevenueSet

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousReserveBenchmark_ne_top_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_ne_top_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.optimalSupportRevenue_le_four_mul_ar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms optimalSupportRevenue_le_four_mul_ar

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.anonymousPricingBenchmark_le_ofReal_optimalSupportRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms anonymousPricingBenchmark_le_ofReal_optimalSupportRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.nondegenerateTriangular_subset_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nondegenerateTriangular_subset_finite

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.finiteTriangular_subset_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteTriangular_subset_regular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.bddAbove_regularOptToARRatios' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bddAbove_regularOptToARRatios

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.sSup_nondegenerateTriangular_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_nondegenerateTriangular_le_finite

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.sSup_finiteTriangularOptToARRatios_le_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_finiteTriangularOptToARRatios_le_regular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.TriangularFrontier.sSup_regularOptToARRatios_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sSup_regularOptToARRatios_le_four

end MathlibExtTest.GameTheory.MechanismDesign.TriangularFrontierSubset
