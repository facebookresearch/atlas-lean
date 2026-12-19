/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PartiallyFairWalshIdentity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (S : Finset (Fin n)) :
    (∑ x : BoolCube n, (∏ i, if x i then p i else 1 - p i) * cubeChi n S x *
      ∏ i ∈ S, (cubeVal (x i) - (2 * p i - 1)) / (2 * Real.sqrt (p i * (1-p i)))) =
      ∏ i ∈ S, 2 * Real.sqrt (p i * (1 - p i)) := by
  have h := (partially_fair_walsh_identity p hp S (cubeChi n S)).2.2
    (fun x => by rw [sq, cubeChi_mul_self])
  simpa using h

/-! Two coordinates with positive-sign probabilities `1/5` and `3/4`, and `S = {0}`. The score is
defined without `cubeChi`, and disagrees with the parity on `S` only at the point `(+1, -1)`. -/

/-- Positive-sign probabilities `1/5` and `3/4`. -/
noncomputable def prob : Fin 2 → ℝ := ![1/5, 3/4]

/-- The first sign, except `-1` at the point `(+1, -1)`. -/
noncomputable def score (x : BoolCube 2) : ℝ :=
  if x 0 = true ∧ x 1 = false then -1 else cubeVal (x 0)

/-- Under the law that makes coordinate `0` fair, the score disagrees with the parity on `{0}`
with probability `1/8`. -/
theorem score_disagreement : (∑ x : BoolCube 2, if score x = cubeChi 2 {0} x then (0 : ℝ) else
    ∏ i, if i ∈ ({0} : Finset (Fin 2)) then (1/2 : ℝ) else
      (if x i then prob i else 1 - prob i)) = 1/8 := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp [Fin.prod_univ_two, score, cubeChi, cubeVal, prob]
  norm_num

example : (∑ x : BoolCube 2, (∏ i, if x i then prob i else 1 - prob i) * score x *
    ∏ i ∈ ({0} : Finset (Fin 2)), (cubeVal (x i) - (2 * prob i - 1)) /
      (2 * Real.sqrt (prob i * (1 - prob i)))) = 3/5 := by
  have hp : ∀ i, prob i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [prob] <;> norm_num
  have hs : ∀ x, score x ^ 2 = 1 := by
    intro x; unfold score; split <;> [norm_num; cases x 0 <;> simp [cubeVal]]
  have h := (partially_fair_walsh_identity prob hp {0} score).2.2 hs
  have hq : Real.sqrt (prob 0 * (1 - prob 0)) = 2/5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num [prob]
  simp only at h
  rw [h, score_disagreement]
  simp [hq]
  norm_num
