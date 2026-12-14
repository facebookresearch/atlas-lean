/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.UnivariateMultiplicityCode
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FinCases

/-! # Regression tests for univariate multiplicity codes -/

namespace Cslib.CodingTheory.UnivariateMultiplicityTests

open Polynomial UnivariateMultiplicity

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def points : Fin 2 → ZMod 5 := ![0, 1]

private noncomputable def square : degreeLT (ZMod 5) 3 := ⟨X ^ 2, mem_degreeLT.mpr (by
  rw [degree_X_pow]
  decide)⟩

-- The entries of an order-three word for `X²` are `a²`, `2a`, `2` (not `a²`, `2a`, `1`).
example : encode points 3 3 square = ![![0, 0, 2], ![1, 2, 2]] := by
  funext i j
  rw [encode_apply]
  fin_cases i <;> fin_cases j <;> simp [points, square, Function.iterate_succ_apply', derivative_pow]

-- The fifth derivative of `X²` is zero. The order itself need not be below the characteristic.
example : encode points 3 6 square 1 5 = 0 := by
  rw [encode_apply]
  simp [square, Function.iterate_succ_apply', derivative_pow]

-- Order one keeps just evaluation: `X²` has values 0 and 1 at the chosen points.
example : encode points 3 1 square = ![![0], ![1]] := by
  funext i j
  rw [encode_apply]
  fin_cases i <;> fin_cases j <;> simp [points, square]

-- Order zero retains no entries, even for a nonzero message.
example : encode points 3 0 square = 0 := Subsingleton.elim _ _

-- `(0,0),(1,2)` differs from zero in two scalar places, but in just one block.
private theorem square_order_two : encode points 3 2 square = ![![0, 0], ![1, 2]] := by
  funext i j
  rw [encode_apply]
  fin_cases i <;> fin_cases j <;> simp [points, square, derivative_pow]

example : (hammingDist (encode points 3 2 square) (encode points 3 2 0) : ℝ) / 2 = 1 / 2 := by
  rw [map_zero, square_order_two]
  have : hammingDist (![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → ZMod 5) 0 = 1 := by decide
  rw [this, Nat.cast_one]

private def binaryPoints : Fin 2 → ZMod 2 := ![0, 1]

-- Independently recover each constant message from the first entry of its first block.
-- There is one free binary symbol in a word of four binary symbols, hence rate `1/4`.
example : (Module.finrank (ZMod 2) (LinearMap.range (encode binaryPoints 1 2)) : ℝ) / 4 = 1 / 4 := by
  have hconst (f : degreeLT (ZMod 2) 1) : (f : (ZMod 2)[X]) = C ((f : (ZMod 2)[X]).coeff 0) :=
    eq_C_of_degree_le_zero (Order.le_of_lt_succ (by exact_mod_cast mem_degreeLT.mp f.property))
  have hinj : Function.Injective (encode binaryPoints 1 2) := by
    intro f g h
    have h₀ := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
    simp only [encode_apply, Fin.val_zero, Function.iterate_zero_apply, binaryPoints,
      Matrix.cons_val_zero, ← coeff_zero_eq_eval_zero] at h₀
    exact Subtype.ext <| (hconst f).trans <| (congrArg C h₀).trans (hconst g).symm
  rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv (ZMod 2) 1).finrank_eq,
    Module.finrank_fin_fun, Nat.cast_one]

-- At the boundary `k = p = sn`, one block at 0 can hold the value and slope of a linear message.
example : (Module.finrank (ZMod 2)
      (LinearMap.range (encode (fun _ : Fin 1 ↦ (0 : ZMod 2)) 2 2)) : ℝ) / ((2 : ℝ) * 1) = 1 := by
  simpa using rate_encode (α := fun _ : Fin 1 ↦ (0 : ZMod 2)) (k := 2) (s := 2)
    (fun _ _ _ ↦ Subsingleton.elim _ _) (by decide) (by decide) (by decide) (by decide)

example : 1 - (3 : ℝ) / (2 * 2) ≤
    (hammingDist (encode points 3 2 square) (encode points 3 2 0) : ℝ) / 2 := by
  apply le_relative_hammingDist_encode (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h
  have h₂ := congrArg (fun f : degreeLT (ZMod 5) 3 ↦ (f : (ZMod 5)[X]).coeff 2) h
  simp [square, coeff_X_pow] at h₂

end Cslib.CodingTheory.UnivariateMultiplicityTests
