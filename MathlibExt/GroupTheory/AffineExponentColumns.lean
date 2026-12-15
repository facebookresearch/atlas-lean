/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Column normalization of affine exponent products

A finite product of bases raised to affine integer expressions can be collected
by variable in a commutative group. The offset becomes one constant factor, and
each variable is applied as a power of one base formed from its coefficient column.
A column whose base is the identity has no effect on the product.
-/

@[expose] public section

namespace AffineExponentProduct

open Finset

variable {R V G : Type*} [CommGroup G]

/-- Evaluate one affine integer exponent per row and multiply the resulting powers. -/
def affineExponentEval (rows : Finset R) (vars : Finset V) (base : R → G)
    (offset : R → ℤ) (coeff : R → V → ℤ) (value : V → ℤ) : G :=
  ∏ r ∈ rows, base r ^ (offset r + ∑ v ∈ vars, coeff r v * value v)

/-- The factor obtained from the constant exponents alone. -/
def exponentOffset (rows : Finset R) (base : R → G) (offset : R → ℤ) : G :=
  ∏ r ∈ rows, base r ^ offset r

/-- Collect each row base with its coefficient for the same variable. -/
def exponentColumn (rows : Finset R) (base : R → G) (coeff : R → V → ℤ) (v : V) : G :=
  ∏ r ∈ rows, base r ^ coeff r v

private theorem pow_sum_eq_prod (a : G) (s : Finset V) (e : V → ℤ) :
    a ^ (∑ v ∈ s, e v) = ∏ v ∈ s, a ^ e v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s fresh ih => rw [sum_insert fresh, zpow_add, prod_insert fresh, ih]

/-- Transpose the product to collect all occurrences of each variable, retaining its
original integer assignment. No assumption that the bases lie in one cyclic subgroup is used. -/
theorem affineExponentEval_eq_columns (rows : Finset R) (vars : Finset V) (base : R → G)
    (offset : R → ℤ) (coeff : R → V → ℤ) (value : V → ℤ) :
    affineExponentEval rows vars base offset coeff value = exponentOffset rows base offset *
      ∏ v ∈ vars, exponentColumn rows base coeff v ^ value v := by
  have regroup : (∏ r ∈ rows, base r ^ (∑ v ∈ vars, coeff r v * value v)) =
      ∏ v ∈ vars, exponentColumn rows base coeff v ^ value v := calc
    _ = ∏ r ∈ rows, ∏ v ∈ vars, (base r ^ coeff r v) ^ value v := by
      refine prod_congr rfl fun r _ => ?_
      rw [pow_sum_eq_prod]
      exact prod_congr rfl fun v _ => zpow_mul _ _ _
    _ = ∏ v ∈ vars, ∏ r ∈ rows, (base r ^ coeff r v) ^ value v := prod_comm
    _ = _ := prod_congr rfl fun v _ => prod_zpow (fun r => base r ^ coeff r v) rows (value v)
  simp only [affineExponentEval, exponentOffset, zpow_add, prod_mul_distrib, regroup]

/-- Moving the constant factor to the target preserves exactly the same witnesses. -/
theorem affineExponentEval_eq_target_iff (rows : Finset R) (vars : Finset V) (base : R → G)
    (offset : R → ℤ) (coeff : R → V → ℤ) (value : V → ℤ) (target : G) :
    affineExponentEval rows vars base offset coeff value = target ↔
      (∏ v ∈ vars, exponentColumn rows base coeff v ^ value v) =
        (exponentOffset rows base offset)⁻¹ * target := by
  rw [affineExponentEval_eq_columns]
  constructor
  · intro h
    have eq := congrArg ((exponentOffset rows base offset)⁻¹ * ·) h
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using eq
  · intro h
    rw [h]
    simp

/-- Only the variables whose grouped bases are nonidentity can affect the value. -/
theorem affineExponentEval_congr_on_nontrivial_columns
    (rows : Finset R) (vars : Finset V) (base : R → G) (offset : R → ℤ) (coeff : R → V → ℤ)
    (left right : V → ℤ)
    (agrees : ∀ v ∈ vars, exponentColumn rows base coeff v ≠ 1 → left v = right v) :
    affineExponentEval rows vars base offset coeff left =
      affineExponentEval rows vars base offset coeff right := by
  simp only [affineExponentEval_eq_columns]
  apply congrArg (exponentOffset rows base offset * ·)
  refine prod_congr rfl fun v hv => ?_
  by_cases trivialColumn : exponentColumn rows base coeff v = 1
  · simp only [trivialColumn, one_zpow]
  · rw [agrees v hv trivialColumn]

end AffineExponentProduct
