/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.NewtonInterpolation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for Newton's form of the interpolating polynomial -/

open Finset Lagrange Polynomial MathlibExt.Analysis.Polynomial
open scoped Polynomial

private noncomputable def nodes (i : Fin 3) : ℝ := i.val

private theorem nodes_injective : Function.Injective nodes := by
  intro i j hij
  change (i.val : ℝ) = (j.val : ℝ) at hij
  exact Fin.ext (by exact_mod_cast hij)

private noncomputable def squared (t : ℝ) := t ^ 2

-- Check the first prefix independently: X has the sampled square values at 0 and 1.
private theorem linear_values (i : Fin 3) (hi : i ≤ 1) :
    (X : ℝ[X]).eval (nodes i) = squared (nodes i) := by
  have hi' : i.val ≤ 1 := hi
  fin_cases i <;> norm_num [nodes, squared] at *

private theorem quadratic_values (i : Fin 3) :
    (X ^ 2 : ℝ[X]).eval (nodes i) = squared (nodes i) := by
  simp [squared]

private theorem prefix_linear : interpolate (Iic (1 : Fin 3)) nodes (squared ∘ nodes) = X := by
  symm
  apply eq_interpolate_of_eval_eq _ nodes_injective.injOn
  · rw [Fin.card_Iic, Nat.cast_withBot, degree_X]
    norm_num
  · exact fun i hi ↦ linear_values i (mem_Iic.mp hi)

private theorem prefix_quadratic :
    interpolate (Iic (2 : Fin 3)) nodes (squared ∘ nodes) = (X ^ 2 : ℝ[X]) := by
  symm
  apply eq_interpolate_of_eval_eq _ nodes_injective.injOn
  · rw [Fin.card_Iic, Nat.cast_withBot, degree_X_pow]
    norm_num
  · exact fun i _ ↦ quadratic_values i

-- With these independently verified polynomials, the coefficient property gives 0, 1, 1.
private theorem coefficient_zero : (dividedDifferences nodes nodes_injective squared).val 0 = 0 :=
  (dividedDifferences_zero _ _ _).trans (by norm_num [squared, nodes])

private theorem coefficient_one : (dividedDifferences nodes nodes_injective squared).val 1 = 1 :=
  ((dividedDifferences nodes nodes_injective squared).property.1 1 X
    (by rw [degree_X]; norm_num) linear_values).trans (by simp)

private theorem coefficient_two : (dividedDifferences nodes nodes_injective squared).val 2 = 1 :=
  ((dividedDifferences nodes nodes_injective squared).property.1 2 (X ^ 2)
    (by rw [degree_X_pow]; norm_num) (fun i _ ↦ quadratic_values i)).trans (by simp)

private theorem nodal_first : nodal (Iio (1 : Fin 3)) nodes = (X : ℝ[X]) := by
  rw [show Iio (1 : Fin 3) = {0} by decide, nodal_eq, prod_singleton]
  norm_num [nodes]

private theorem nodal_second : nodal (Iio (2 : Fin 3)) nodes = X * (X - C 1) := by
  rw [show Iio (2 : Fin 3) = {0, 1} by decide, nodal_eq, prod_pair (by decide)]
  norm_num [nodes]

-- Compute the complete Newton sum, independently of the new theorem.
example : interpolate (Iic (2 : Fin 3)) nodes (squared ∘ nodes) =
    ∑ k ∈ Iic (2 : Fin 3), C ((dividedDifferences nodes nodes_injective squared).val k) *
      nodal (Iio k) nodes := by
  rw [prefix_quadratic, show Iic (2 : Fin 3) = univ by decide, Fin.sum_univ_three,
    coefficient_zero, coefficient_one, coefficient_two, nodal_first, nodal_second]
  simp only [map_zero, zero_mul, map_one, one_mul, zero_add]
  ring

-- Check the extension step and its degree bound without using the new theorem.
example : interpolate (Iic (2 : Fin 3)) nodes (squared ∘ nodes) =
    interpolate (Iic (1 : Fin 3)) nodes (squared ∘ nodes) +
      C ((dividedDifferences nodes nodes_injective squared).val 2) *
        nodal (Iio (2 : Fin 3)) nodes := by
  rw [prefix_quadratic, prefix_linear, coefficient_two, nodal_second, map_one, one_mul]
  ring

example : (interpolate (Iic (2 : Fin 3)) nodes (squared ∘ nodes)).degree = 2 := by
  rw [prefix_quadratic, degree_X_pow]
  norm_num

-- Client: the single-node case includes only the constant term.
example (x : Fin 1 → ℝ) (hx : Function.Injective x) (f : ℝ → ℝ) :
    interpolate (Iic (0 : Fin 1)) x (f ∘ x) = C (f (x 0)) := by
  have h := ((interpolate_prefix_eq_newton x hx f).1 0).1
  rw [show Iic (0 : Fin 1) = {0} by decide, sum_singleton, dividedDifferences_zero,
    show Iio (0 : Fin 1) = ∅ by decide, nodal_empty, mul_one] at h
  exact h
