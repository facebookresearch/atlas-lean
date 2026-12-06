/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Opposite

/-!
# Idempotents act centrally on rigid modules

Let `M` be a right `R`-module (a module over `Rᵐᵒᵖ`) that is rigid: `m a a = 0` implies `m a = 0`. Then
every idempotent `e` acts centrally: `m e r = m r e` for all `r`.

## Main declarations

* `MulOpposite.op_smul_op_smul_comm_of_rigid_of_idempotent`
-/

@[expose] public section

open MulOpposite

namespace MulOpposite

/-- In a rigid right module (`m a a = 0 → m a = 0`), an idempotent `e` commutes with every `r` in its
action: `op r • op e • m = op e • op r • m`. -/
theorem op_smul_op_smul_comm_of_rigid_of_idempotent {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M]
    (hrigid : ∀ (m : M) (a : R), op a • (op a • m) = 0 → op a • m = 0)
    (e : R) (he : e * e = e) (r : R) (m : M) :
    op r • (op e • m) = op e • (op r • m) := by
  have he1 : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he, sub_self]
  have h1e : (1 - e) * e = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  have ha : (e * r * (1 - e)) * (e * r * (1 - e)) = 0 := by
    have h : (e * r * (1 - e)) * (e * r * (1 - e)) = e * r * ((1 - e) * e) * r * (1 - e) := by
      simp only [mul_assoc]
    rw [h, h1e, mul_zero, zero_mul, zero_mul]
  have hb : ((1 - e) * r * e) * ((1 - e) * r * e) = 0 := by
    have h : ((1 - e) * r * e) * ((1 - e) * r * e) = (1 - e) * r * (e * (1 - e)) * r * e := by
      simp only [mul_assoc]
    rw [h, he1, mul_zero, zero_mul, zero_mul]
  have hma : op (e * r * (1 - e)) • m = 0 := by
    apply hrigid
    suffices h : op ((e * r * (1 - e)) * (e * r * (1 - e))) • m = 0 by
      rwa [op_mul, mul_smul] at h
    rw [ha, op_zero, zero_smul]
  have hmb : op ((1 - e) * r * e) • m = 0 := by
    apply hrigid
    suffices h : op (((1 - e) * r * e) * ((1 - e) * r * e)) • m = 0 by
      rwa [op_mul, mul_smul] at h
    rw [hb, op_zero, zero_smul]
  have h1 : op (e * r) • m = op (e * r * e) • m := by
    have heq : e * r * (1 - e) = e * r - e * r * e := by
      rw [mul_sub, mul_one]
    rw [heq, op_sub, sub_smul] at hma
    exact sub_eq_zero.mp hma
  have h2 : op (r * e) • m = op (e * r * e) • m := by
    have heq : (1 - e) * r * e = r * e - e * r * e := by
      have h0 : (1 - e) * r = r - e * r := by rw [sub_mul, one_mul]
      rw [h0, sub_mul]
    rw [heq, op_sub, sub_smul] at hmb
    exact sub_eq_zero.mp hmb
  have lhs : op r • (op e • m) = op (e * r) • m := by
    rw [← mul_smul (op r) (op e), ← op_mul e r]
  have rhs_eq : op e • (op r • m) = op (r * e) • m := by
    rw [← mul_smul (op e) (op r), ← op_mul r e]
  rw [lhs, rhs_eq, h1, h2]

end MulOpposite
