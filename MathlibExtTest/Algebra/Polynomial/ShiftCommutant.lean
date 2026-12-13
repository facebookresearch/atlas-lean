/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Polynomial.ShiftCommutant
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.ZMod.Basic

open Polynomial PolynomialShiftCommutant
open scoped Polynomial

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.8, p. 18, https://www.jirka.org/ra/.
example (a b : ℝ) (p q : ℝ[X]) :
    derivative (a • p + b • q) = a • derivative p + b • derivative q := by simp

-- Evaluation at b extends to translation by b, even over the integers (not a field).
example (b : ℤ) {T : ℤ[X] →ₗ[ℤ] ℤ[X]} (h : Function.Commute T (taylor (2 : ℤ)))
    (h0 : ∀ p : ℤ[X], (T p).eval 0 = p.eval b) : T = taylor b := by
  apply (functional_extension (leval b)).unique
  · exact ⟨(one_shift_iff T (by norm_num : (2 : ℤ) ≠ 0)).mp h, h0⟩
  · exact ⟨fun a p => by simp [taylor_taylor, add_comm], fun p => by simp [taylor_eval]⟩

-- In characteristic two, multiplication by X² commutes with differentiation but not with
-- the unit shift. Polynomials here are not identified with their functions on the field.
example : ∃ T : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X],
    Function.Commute T derivative ∧ ¬ Function.Commute T (taylor (1 : ZMod 2)) := by
  refine ⟨LinearMap.mulLeft (ZMod 2) (X ^ 2), fun p => ?_, ?_⟩
  · simp only [LinearMap.mulLeft_apply, derivative_mul, derivative_pow]
    have he : (2 : ZMod 2) = 0 := by decide
    simp [he]
  · intro h; have he := congrArg (Polynomial.eval 0) (h 1)
    simp [LinearMap.mulLeft_apply] at he

-- On a finite field the extension from the zero functional is not unique: X²−X vanishes
-- at every scalar and is invariant under field translations, but is a nonzero polynomial.
example : ∃ T : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X], T ≠ 0 ∧
    (∀ a : ZMod 2, Function.Commute T (taylor a)) ∧ ∀ p, (T p).eval 0 = 0 := by
  let g : (ZMod 2)[X] := X ^ 2 - X
  refine ⟨LinearMap.mulLeft (ZMod 2) g, ?_, ?_, ?_⟩
  · intro h; have he := congrArg (fun T : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X] => (T 1).coeff 2) h
    simp [g, LinearMap.mulLeft_apply, coeff_X_pow, coeff_X] at he
  · intro a p
    have hg : taylor a g = g := by
      fin_cases a
      · exact taylor_zero _
      · change taylor (1 : ZMod 2) (X ^ 2 - X) = X ^ 2 - X
        have h₂ : (2 : (ZMod 2)[X]) = 0 := by
          calc (2 : (ZMod 2)[X]) = C ((2 : ℕ) : ZMod 2) := (map_natCast C 2).symm
            _ = 0 := by rw [ZMod.natCast_self, C_0]
        rw [map_sub, taylor_X_pow, taylor_X, C_1, add_sq, h₂]; ring
    simp only [LinearMap.mulLeft_apply, taylor_mul, hg]
  · intro p; simp [LinearMap.mulLeft_apply, g]
