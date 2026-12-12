/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.NonUnitalFreeProduct.Evaluation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Distinct factor units and ordered nonunital evaluation

The zero and identity homomorphisms from integers give distinct images of the
two factor elements 1. Two noncommuting idempotent integer matrices define
genuine nonunital factor homomorphisms. Their public free-product lift sends
the ordered product of the factor elements to a nonzero matrix and the
reversed product to zero.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Matrix

namespace NonUnitalFreeProductFactorOrderConsumer

open Algebra.NonUnitalFreeProduct

private def collapse : Carrier ℤ ℤ ℤ →ₙₐ[ℤ] ℤ :=
  lift ℤ ℤ ℤ ℤ (0 : ℤ →ₙₐ[ℤ] ℤ) (NonUnitalAlgHom.id ℤ ℤ)

-- The two copies of 1 remain distinct: the lift need not preserve either unit.
example : inl ℤ ℤ ℤ 1 ≠ inr ℤ ℤ ℤ 1 := by
  intro h
  have hv := congrArg collapse h
  change lift ℤ ℤ ℤ ℤ (0 : ℤ →ₙₐ[ℤ] ℤ) (NonUnitalAlgHom.id ℤ ℤ)
      (inl ℤ ℤ ℤ 1) =
    lift ℤ ℤ ℤ ℤ (0 : ℤ →ₙₐ[ℤ] ℤ) (NonUnitalAlgHom.id ℤ ℤ) (inr ℤ ℤ ℤ 1) at hv
  rw [lift_inl, lift_inr] at hv
  have hzero : (0 : ℤ) = 1 := by simpa using hv
  exact zero_ne_one hzero

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private def P : Mat := !![1, 1; 0, 0]
private def Q : Mat := !![0, 0; 0, 1]

private theorem P_idempotent : P * P = P := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

private theorem Q_idempotent : Q * Q = Q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]

private def idempotentHom (E : Mat) (hE : E * E = E) : ℤ →ₙₐ[ℤ] Mat where
  toFun n := n • E
  map_zero' := zero_smul ℤ E
  map_add' a b := add_smul a b E
  map_smul' a b := mul_smul a b E
  map_mul' a b := by
    symm
    calc
      (a • E) * (b • E) = a • (b • (E * E)) := by
        rw [smul_mul_assoc, mul_smul_comm]
      _ = (a * b) • E := by rw [hE, mul_smul]

private def alpha : ℤ →ₙₐ[ℤ] Mat := idempotentHom P P_idempotent
private def beta : ℤ →ₙₐ[ℤ] Mat := idempotentHom Q Q_idempotent
private theorem alpha_apply (n : ℤ) : alpha n = n • P := rfl
private theorem beta_apply (n : ℤ) : beta n = n • Q := rfl
private def ordered : Carrier ℤ ℤ ℤ →ₙₐ[ℤ] Mat := lift ℤ ℤ ℤ Mat alpha beta

-- Multiplication order survives in the public lift, with no supplied output law.
example :
    (ordered (inl ℤ ℤ ℤ 1 * inr ℤ ℤ ℤ 1)) 0 1 = 1 ∧
      ordered (inr ℤ ℤ ℤ 1 * inl ℤ ℤ ℤ 1) = 0 := by
  constructor
  · change (lift ℤ ℤ ℤ Mat alpha beta (inl ℤ ℤ ℤ 1 * inr ℤ ℤ ℤ 1)) 0 1 = 1
    rw [map_mul, lift_inl, lift_inr]
    norm_num [alpha_apply, beta_apply, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · change lift ℤ ℤ ℤ Mat alpha beta (inr ℤ ℤ ℤ 1 * inl ℤ ℤ ℤ 1) = 0
    rw [map_mul, lift_inr, lift_inl]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [alpha_apply, beta_apply, P, Q, Matrix.mul_apply, Fin.sum_univ_two]

end NonUnitalFreeProductFactorOrderConsumer
