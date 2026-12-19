/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.HighDimensional.WeightedLasso
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for Lasso with penalty loadings and post-Lasso

* Use: soft thresholding. With one observation `d = 3` of the regressor `1`, penalty level `2`
  and unit loading, the Lasso estimate is `2`, not the least-squares fit `3`; by
  `isLassoEstimator_iff_mem_lassoEstimators` it is also a Lasso estimator `IsLassoEstimator` with
  tuning parameter `τ = 1`.
* Use: the loadings scale the penalty. With loading `0` the same data give the least-squares
  fit `3` as a Lasso estimate.
* Boundary: on the empty set of coordinates the only post-Lasso estimate is `0`.
* Existence for every nonnegative penalty level.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExtTest.Probability.Statistics.HighDimensional.WeightedLasso

open MathlibExt.Probability.Statistics.HighDimensional

/-- The Lasso criterion for one observation `d = 3` of the regressor `1`, with loading `γ`. -/
private theorem lassoCriterion_three (lam γ b : ℝ) :
    lassoCriterion lam (fun _ : Fin 1 => γ) (fun (_ : Fin 1) (_ : Fin 1) => 1)
      (fun (_ : Fin 1) => 3) (fun _ => b) =
      (3 - b) ^ 2 + lam * |γ * b| := by
  simp [lassoCriterion, leastSquaresCriterion, mulVec_diagonal, dotProduct]

/-- Use: soft thresholding. With one observation `d = 3` of the regressor `1`, penalty level
`λ = 2` and unit loading, `β = 2` minimizes `(3 - β)² + 2|β|`; it is then also a Lasso estimator
`IsLassoEstimator` with tuning parameter `τ = λ / (2n) = 1`. -/
example : (fun _ => (2 : ℝ)) ∈
      lassoEstimators 2 (fun _ : Fin 1 => 1) (fun (_ : Fin 1) (_ : Fin 1) => 1)
        (fun (_ : Fin 1) => (3 : ℝ)) ∧
    IsLassoEstimator (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) (fun _ => 3) 1
      (fun _ => 2) := by
  have h : (fun _ => (2 : ℝ)) ∈
      lassoEstimators 2 (fun _ : Fin 1 => 1) (fun (_ : Fin 1) (_ : Fin 1) => 1)
        (fun (_ : Fin 1) => (3 : ℝ)) := by
    intro β'
    have hβ' : β' = fun _ => β' 0 := funext fun j => by fin_cases j; rfl
    rw [hβ', lassoCriterion_three, lassoCriterion_three]
    rcases le_or_gt 0 (β' 0) with h | h
    · rw [one_mul, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg h]
      nlinarith [sq_nonneg (β' 0 - 2)]
    · rw [one_mul, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_neg h]
      nlinarith
  refine ⟨h, (isLassoEstimator_iff_mem_lassoEstimators one_pos _ _ _ _).2 ⟨one_pos, ?_⟩⟩
  convert h using 2
  norm_num

/-- Use: with loading `0` the penalty vanishes, and the least-squares fit `β = 3` is a Lasso
estimate for the same data. -/
example : (fun _ => (3 : ℝ)) ∈
    lassoEstimators 2 (fun _ : Fin 1 => 0) (fun (_ : Fin 1) (_ : Fin 1) => 1)
      (fun (_ : Fin 1) => (3 : ℝ)) := by
  intro β'
  have hβ' : β' = fun _ => β' 0 := funext fun j => by fin_cases j; rfl
  rw [hβ', lassoCriterion_three, lassoCriterion_three]
  simp only [zero_mul, abs_zero, mul_zero, add_zero]
  nlinarith [sq_nonneg (3 - β' 0)]

/-- Boundary: on the empty set of coordinates the only post-Lasso estimate is `0`. -/
example {n p : ℕ} (f : Fin n → Fin p → ℝ) (d : Fin n → ℝ) :
    postLassoEstimators ∅ f d = {0} := by
  ext β
  simp only [postLassoEstimators, Set.subset_empty_iff, Function.support_eq_empty_iff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun β' hβ' => by rw [hβ']⟩

/-- Existence for every nonnegative penalty level and all loadings. -/
example {n p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (γ : Fin p → ℝ) (f : Fin n → Fin p → ℝ)
    (d : Fin n → ℝ) : ∃ β, ∀ β', lassoCriterion lam γ f d β ≤ lassoCriterion lam γ f d β' :=
  lassoEstimators_nonempty hlam γ f d

end MathlibExtTest.Probability.Statistics.HighDimensional.WeightedLasso
