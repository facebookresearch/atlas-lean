/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.DividedDifferences
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Lagrange Polynomial

private theorem singleton_injective : Function.Injective (fun _ : Fin 1 => (2 : ℝ)) := by
  intro i j _
  fin_cases i
  fin_cases j
  rfl

-- The one-node interpolant for the square function at 2 is the constant 4.
example : (dividedDifferences (fun _ : Fin 1 => (2 : ℝ))
    singleton_injective (fun t => t ^ 2)).val 0 = 4 := by
  refine ((dividedDifferences _ singleton_injective _).property.1 0
    (C 4) degree_C_le ?_).trans ?_
  · intro i _
    norm_num
  · simp

private noncomputable def reverseNodes : Fin 2 → ℝ := ![3, 1]

private theorem reverseNodes_injective : Function.Injective reverseNodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [reverseNodes] at h <;> rfl

-- The line through (3, 9) and (1, 1) is 4t - 3; the order of the nodes is decreasing.
example : (dividedDifferences reverseNodes reverseNodes_injective (fun t => t ^ 2)).val 1 = 4 := by
  refine ((dividedDifferences reverseNodes reverseNodes_injective (fun t => t ^ 2)).property.1
    1 (C 4 * X - C 3) ?_ ?_).trans ?_
  · exact degree_sub_le_of_le (degree_C_mul_X_le (4 : ℝ)) (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1)))
  · intro i _
    fin_cases i <;> norm_num [reverseNodes, eval_sub, eval_mul]
  · norm_num [coeff_sub, coeff_C_mul_X, coeff_C]

-- The coefficient at index 1 is zero for a nonzero constant (not its leading coefficient).
example : (dividedDifferences reverseNodes reverseNodes_injective (fun _ => 7)).val 1 = 0 := by
  refine ((dividedDifferences reverseNodes reverseNodes_injective (fun _ => 7)).property.1
    1 (C 7) (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))) (by simp)).trans ?_
  norm_num [coeff_C]

private noncomputable def nodes : Fin 3 → ℝ := ![0, 1, 3]

private theorem nodes_injective : Function.Injective nodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [nodes] at h <;> rfl

-- For t² at (0, 1, 3), the successive prefix interpolants are 0, X and X².
private theorem square_coefficients (j : Fin 3) :
    (dividedDifferences nodes nodes_injective (fun t => t ^ 2)).val j = ![0, 1, 1] j := by
  let a := dividedDifferences nodes nodes_injective (fun t => t ^ 2)
  fin_cases j
  · refine (a.property.1 0 0 (by simp) ?_).trans ?_
    · intro i hi
      have hi₀ : i = 0 := le_antisymm hi (Fin.zero_le _)
      subst i
      norm_num [nodes]
    · simp
  · refine (a.property.1 1 X degree_X_le ?_).trans ?_
    · intro i hi
      fin_cases i <;> norm_num [nodes, eval_X] at *
    · simp [coeff_X]
  · refine (a.property.1 2 (X ^ 2) (degree_X_pow_le 2) ?_).trans ?_
    · intro i _
      simp only [eval_pow, eval_X]
    · simp [coeff_X_pow]

-- Compute the Newton sum directly: 0 + t + t(t - 1) = t², also away from the nodes.
private theorem square_newton_sum (t : ℝ) :
    (∑ j, (dividedDifferences nodes nodes_injective (fun s => s ^ 2)).val j *
      ∏ i ∈ Iio j, (t - nodes i)) = t ^ 2 := by
  have h₀ : Iio (0 : Fin 3) = ∅ := by decide
  have h₁ : Iio (1 : Fin 3) = {0} := by decide
  have h₂ : Iio (2 : Fin 3) = {0, 1} := by decide
  simp only [square_coefficients]
  simp [Fin.sum_univ_three, h₀, h₁, h₂, nodes]
  ring

-- Client: evaluate the public Newton form at 2, which is not an interpolation node.
example : evalInterpolant nodes (fun t => t ^ 2) 2 = 4 :=
  ((dividedDifferences nodes nodes_injective (fun t => t ^ 2)).property.2 2).trans
    ((square_newton_sum 2).trans (by norm_num))
