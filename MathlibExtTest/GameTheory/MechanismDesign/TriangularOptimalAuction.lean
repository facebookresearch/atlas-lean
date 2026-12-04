/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Clients, boundary cases, and negative controls for J Lemma 1

1. Two heterogeneous finite triangular buyers (`TRI(4, q = 1/2)`, `TRI(2, q = 1/2)`):
   - exact descending SPM revenue `5/2`,
   - `IsGreatest` over both `IsSupportAdmissible` and `IsBayesianAdmissible` mechanisms,
   - `sequentialPostedPriceBenchmark = ENNReal.ofReal (5/2)`,
   - negative control: ascending order (`Equiv.swap 0 1`) earns `2 < 5/2`.
2. Tied top values with a `q = 1` point mass (`TRI(4, q = 1/2)` and `Measure.dirac 4`):
   - both descending orders earn `4` and attain `IsGreatest`.
3. Mixed triangular + point-mass + zero-value (`v = ![4, 2, 0]`) and empty `Fin 0` boundaries.
4. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularOptimalAuction

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private def θ4 : TriParam := ⟨4, 4, by norm_num, by norm_num⟩
private def θ2 : TriParam := ⟨2, 2, by norm_num, by norm_num⟩

private noncomputable def νHetero : Fin 2 → Measure ℝ := ![triLaw θ4, triLaw θ2]
private def vHetero : Fin 2 → ℝ := ![4, 2]
private noncomputable def qHetero : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem hHetero :
    ∀ i : Fin 2, IsFiniteTriangularLawWith (νHetero i) (vHetero i) (qHetero i) := by
  intro i
  fin_cases i
  · simpa [νHetero, vHetero, qHetero, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νHetero, vHetero, qHetero, θ2, show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ2

private theorem hdescHetero : Antitone (vHetero ∘ (1 : Equiv.Perm (Fin 2))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vHetero]
  norm_num

/-- Exact descending SPM revenue on `![TRI(4, 1/2), TRI(2, 1/2)]` is `5/2`. -/
theorem hetero_descending_revenue :
    sequentialPostedPriceRevenue νHetero 1 vHetero = 5 / 2 := by
  rw [sequentialPostedPriceRevenue_finiteTriangular_one νHetero hHetero, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
  norm_num [vHetero, qHetero]

/-- `5/2` is the exact `IsGreatest` over both `IsSupportAdmissible` and `IsBayesianAdmissible`
mechanisms, and equals `sequentialPostedPriceBenchmark`. -/
theorem hetero_optimal_and_benchmark :
    IsGreatest
      {R | ∃ S p x, IsSupportAdmissible νHetero S p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi νHetero) = R} (5 / 2) ∧
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible νHetero p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi νHetero) = R} (5 / 2) ∧
    sequentialPostedPriceBenchmark νHetero = ENNReal.ofReal (5 / 2) := by
  rw [← hetero_descending_revenue]
  exact ⟨isGreatest_finiteTriangular_supportOptimalRevenue νHetero hHetero hdescHetero,
    isGreatest_finiteTriangular_optimalRevenue νHetero hHetero hdescHetero,
    sequentialPostedPriceBenchmark_finiteTriangular νHetero hHetero hdescHetero⟩

/-- **Negative control:** offering the lower-top buyer first (`Equiv.swap 0 1`) earns `2 < 5/2`. -/
theorem hetero_ascending_lt :
    sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero = 2 ∧
      sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero <
        sequentialPostedPriceRevenue νHetero 1 vHetero := by
  have hasc : sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero = 2 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular νHetero hHetero (Equiv.swap 0 1),
      Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
    norm_num [vHetero, qHetero]
  refine ⟨hasc, ?_⟩
  rw [hasc, hetero_descending_revenue]
  norm_num

/-! ### Tied top values with a `q = 1` point mass (`v₀ = v₁ = 4`) -/

private noncomputable def νTie : Fin 2 → Measure ℝ := ![triLaw θ4, Measure.dirac 4]
private def vTie : Fin 2 → ℝ := ![4, 4]
private noncomputable def qTie : Fin 2 → ℝ := ![1 / 2, 1]

private theorem hTie :
    ∀ i : Fin 2, IsFiniteTriangularLawWith (νTie i) (vTie i) (qTie i) := by
  intro i
  fin_cases i
  · simpa [νTie, vTie, qTie, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νTie, vTie, qTie] using IsFiniteTriangularLawWith.dirac (show (0 : ℝ) ≤ 4 by norm_num)

private theorem hdescTie1 : Antitone (vTie ∘ (1 : Equiv.Perm (Fin 2))) := by
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [vTie]

private theorem hdescTieSwap : Antitone (vTie ∘ Equiv.swap (0 : Fin 2) 1) := by
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [vTie]

/-- Both descending orders across tied top values (`triLaw` and `Measure.dirac`) earn `4`
and attain the exact optimum. -/
theorem tie_orders_both_optimal :
    sequentialPostedPriceRevenue νTie 1 vTie = 4 ∧
      sequentialPostedPriceRevenue νTie (Equiv.swap 0 1) vTie = 4 ∧
      IsGreatest
        {R | ∃ S p x, IsSupportAdmissible νTie S p x ∧
          ∫ t, ∑ i, x t i ∂(Measure.pi νTie) = R} 4 := by
  have h1 : sequentialPostedPriceRevenue νTie 1 vTie = 4 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one νTie hTie, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
    norm_num [vTie, qTie]
  have h2 : sequentialPostedPriceRevenue νTie (Equiv.swap 0 1) vTie = 4 := by
    rw [← sequentialPostedPriceRevenue_descending_eq νTie (fun i => (hTie i).v_nonneg)
      hdescTie1 hdescTieSwap, h1]
  refine ⟨h1, h2, ?_⟩
  rw [← h1]
  exact isGreatest_finiteTriangular_supportOptimalRevenue νTie hTie hdescTie1

/-! ### Mixed triangular + point mass + `v = 0` and empty `Fin 0` boundaries -/

private noncomputable def νMix : Fin 3 → Measure ℝ :=
  ![triLaw θ4, Measure.dirac 2, Measure.dirac 0]
private def vMix : Fin 3 → ℝ := ![4, 2, 0]
private noncomputable def qMix : Fin 3 → ℝ := ![1 / 2, 1, 1]

private theorem hMix :
    ∀ i : Fin 3, IsFiniteTriangularLawWith (νMix i) (vMix i) (qMix i) := by
  intro i
  fin_cases i
  · simpa [νMix, vMix, qMix, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νMix, vMix, qMix] using IsFiniteTriangularLawWith.dirac (show (0 : ℝ) ≤ 2 by norm_num)
  · simpa [νMix, vMix, qMix] using IsFiniteTriangularLawWith.dirac le_rfl

private theorem hdescMix : Antitone (vMix ∘ (1 : Equiv.Perm (Fin 3))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vMix]
  norm_num

/-- On `![TRI(4, 1/2), dirac 2, dirac 0]`, optimal revenue is `3`. -/
theorem mix_zero_optimal :
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible νMix p x ∧ ∫ t, ∑ i, x t i ∂(Measure.pi νMix) = R} 3 := by
  have hrev : sequentialPostedPriceRevenue νMix 1 vMix = 3 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one νMix hMix, Fin.sum_univ_three]
    have hf0 : Finset.univ.filter (fun j : Fin 3 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 3 => j < 1) = {0} := by decide
    have hf2 : Finset.univ.filter (fun j : Fin 3 => j < 2) = {0, 1} := by decide
    rw [hf0, hf1, hf2, Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [vMix, qMix]
  rw [← hrev]
  exact isGreatest_finiteTriangular_optimalRevenue νMix hMix hdescMix

/-- Empty buyer set `Fin 0` has optimal revenue `0`. -/
example :
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible (Fin.elim0 : Fin 0 → Measure ℝ) p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi (Fin.elim0 : Fin 0 → Measure ℝ)) = R} 0 := by
  have h0 : ∀ i : Fin 0, IsFiniteTriangularLawWith (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i) :=
    fun i => i.elim0
  have hdesc : Antitone ((Fin.elim0 : Fin 0 → ℝ) ∘ (1 : Equiv.Perm (Fin 0))) :=
    fun i => i.elim0
  have hrev : sequentialPostedPriceRevenue (Fin.elim0 : Fin 0 → Measure ℝ) 1 Fin.elim0 = 0 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one _ h0]
    simp
  rw [← hrev]
  exact isGreatest_finiteTriangular_optimalRevenue _ h0 hdesc

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_descendingSPM_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_descendingSPM_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_descendingSPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_descendingSPM

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_finiteTriangular_supportOptimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_finiteTriangular_supportOptimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_finiteTriangular_optimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_finiteTriangular_optimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_finiteTriangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceBenchmark_finiteTriangular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_descending_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceRevenue_descending_eq

end MathlibExtTest.GameTheory.MechanismDesign.TriangularOptimalAuction
