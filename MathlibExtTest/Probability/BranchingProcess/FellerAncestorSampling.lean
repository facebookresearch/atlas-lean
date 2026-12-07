/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.FellerAncestorSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Boundary and arithmetic checks for Feller ancestor sampling -/

open MathlibExt.Probability.FellerGenealogy
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.FellerGenealogy

private theorem sum_two_tuples (f : (Fin 2 → Fin 2) → ℝ≥0∞) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply]

private theorem counts_two_tuples :
    sampledAncestorCount (l := 1) (![0, 0] : Fin 2 → Fin 2) = 1 ∧
    sampledAncestorCount (l := 1) (![0, 1] : Fin 2 → Fin 2) = 2 ∧
    sampledAncestorCount (l := 1) (![1, 0] : Fin 2 → Fin 2) = 2 ∧
    sampledAncestorCount (l := 1) (![1, 1] : Fin 2 → Fin 2) = 1 := by decide

-- Biased sampling: repeated labels and distinct labels partition the four ordered tuples.
example : sampledAncestorCountWeight (l := 1) (![1, 2] : Fin 2 → ℝ≥0) 2 1 =
    ((5 / 9 : ℝ≥0) : ℝ≥0∞) ∧
    sampledAncestorCountWeight (l := 1) (![1, 2] : Fin 2 → ℝ≥0) 2 2 =
      ((4 / 9 : ℝ≥0) : ℝ≥0∞) := by
  let m : Fin 2 → ℝ≥0 := ![1, 2]
  change sampledAncestorCountWeight (l := 1) m 2 1 = _ ∧
    sampledAncestorCountWeight (l := 1) m 2 2 = _
  have hm : totalFamilyMass (l := 1) m = 3 := by
    norm_num [totalFamilyMass, Fin.sum_univ_two, m]
  have h0 : ancestorSamplingWeight (l := 1) m 0 = 1 / 3 := by
    rw [ancestorSamplingWeight, hm]
    norm_num [m]
  have h1 : ancestorSamplingWeight (l := 1) m 1 = 2 / 3 := by
    rw [ancestorSamplingWeight, hm]
    norm_num [m]
  obtain ⟨h00, h01, h10, h11⟩ := counts_two_tuples
  constructor <;>
    rw [sampledAncestorCountWeight_eq_sum, sum_two_tuples] <;>
    simp only [h00, h01, h10, h11, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h0, h1, Nat.reduceEq, ↓reduceIte, zero_add, add_zero,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj] <;> norm_num

-- A singleton family law is deterministic for any mass.
example (mass : Fin 1 → ℝ≥0) : ancestorSamplingWeight (l := 0) mass 0 = 1 := by
  simpa only [Fin.sum_univ_one] using sum_ancestorSamplingWeight (l := 0) mass

-- With all masses zero it is specifically label 0, not merely some deterministic label.
example : ancestorSamplingPMF (l := 1) (fun _ => 0) (0 : Fin 2) = 1 ∧
    ancestorSamplingPMF (l := 1) (fun _ => 0) (1 : Fin 2) = 0 ∧
    sampledAncestorCountWeight (l := 1) (fun _ => 0) 2 1 = 1 := by
  have hz (i : Fin 2) : ancestorSamplingWeight (l := 1) (fun _ => 0) i =
      if i = 0 then 1 else 0 := by
    simp [ancestorSamplingWeight, totalFamilyMass]
  obtain ⟨h00, h01, h10, h11⟩ := counts_two_tuples
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨by simp [hz], by simp [hz, hne], ?_⟩
  rw [sampledAncestorCountWeight_eq_sum, sum_two_tuples]
  simp [h00, h01, h10, h11, hz, hne, Fin.prod_univ_two]

-- Three available families cannot all be represented by two draws.
example (mass : Fin 3 → ℝ≥0) : sampledAncestorCountWeight (l := 2) mass 2 3 = 0 :=
  sampledAncestorCountWeight_eq_zero_of_lt mass (by decide)

-- The closed law averages over the masses; it differs from the fixed (1,2) calculation.
example : fellerAncestorCountProbability 2 2 1 = 2 / 3 ∧
    fellerAncestorCountProbability 2 2 2 = 1 / 3 := by
  norm_num [fellerAncestorCountProbability, show Nat.ascFactorial 2 2 = 6 by decide,
    show Nat.choose 2 1 = 2 by decide, show Nat.choose 2 2 = 1 by decide,
    show Nat.choose 1 1 = 1 by decide]

end MathlibExtTest.Probability.FellerGenealogy
