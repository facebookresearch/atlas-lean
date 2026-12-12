/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LovaszThetaWeighted
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the weighted Lovász theta number

* The primal Slater point `½ I` is feasible for the empty graph on two vertices, and for the
  weights `(1, 1)` the matrix `3I - J_w` is positive definite, so `(3, J_w)` is a feasible point
  of the dual program.
* For the complete graph on two vertices with weights `(1, 2)`, the largest weight of a stable set
  is `2`: stable sets have at most one vertex.
-/

open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta

namespace LovaszThetaWeightedTests

example : IsThetaPrimalFeasible (⊥ : SimpleGraph (Fin 2))
    ((1 / (Fintype.card (Fin 2) : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  isThetaPrimalFeasible_smul_one _

example : (3 : ℝ) ∈ thetaDualValues (⊥ : SimpleGraph (Fin 2)) ![1, 1] := by
  refine ⟨sqrtWeightMatrix ![1, 1], isThetaDualFeasible_sqrtWeightMatrix _ _ ?_⟩
  refine (posDef_sub_sqrtWeightMatrix _ ?_).posSemidef
  simp [Fin.sum_univ_two]
  norm_num

example : weightedIndepNum (⊤ : SimpleGraph (Fin 2)) ![1, 2] = 2 := by
  classical
  apply le_antisymm
  · unfold weightedIndepNum
    refine Finset.sup_le fun S hS => ?_
    have hS' : (⊤ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2)) := by
      simpa using hS
    have hcard : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      exact hS' ha hb hab (by simp [hab])
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
    calc ∑ v ∈ S, (![1, 2] : Fin 2 → ℕ) v ≤ ∑ v ∈ {a}, (![1, 2] : Fin 2 → ℕ) v :=
          Finset.sum_le_sum_of_subset ha
      _ ≤ 2 := by fin_cases a <;> simp
  · unfold weightedIndepNum
    refine le_trans ?_
      (Finset.le_sup (f := fun S : Finset (Fin 2) => ∑ v ∈ S, (![1, 2] : Fin 2 → ℕ) v)
        (b := {1}) ?_)
    · simp
    · simp

end LovaszThetaWeightedTests
