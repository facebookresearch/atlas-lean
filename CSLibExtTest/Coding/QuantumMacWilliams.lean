/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.QuantumMacWilliams

/-! # Checks for the homogeneous quantum MacWilliams identity -/

open Cslib.CodingTheory.QuantumCode MathlibExt.Quantum.PauliExpansion
open MathlibExt.Quantum.PauliXZ Matrix

namespace QuantumMacWilliamsTest

private abbrev Q := Fin 1 → ZMod 2
private abbrev bit (t : ZMod 2) : Q := fun _ => t

private lemma sum_qubit (f : Q → ℂ) : ∑ q, f q = f (bit 0) + f (bit 1) := by
  let e := (Equiv.funUnique (Fin 1) (ZMod 2)).symm
  calc
    ∑ q, f q = ∑ t, f (e t) := (e.sum_comp f).symm
    _ = _ := Fin.sum_univ_two _

private noncomputable def diagQ (r : ℂ) : Matrix Q Q ℂ :=
  diagonal fun q => if q 0 = 0 then 1 else r

-- The distinct diagonals (1,2) and (1,3) have traces 3 and 4, but product trace 7.
-- Evaluate the two trace definitions independently, without using the transform.
private lemma evalA (x y : ℂ) :
    shorLaflammeA (diagQ 2) (diagQ 3) x y = x + y / 6 := by
  simp only [shorLaflammeA, Fintype.sum_prod_type, sum_qubit, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, hermPauli, Matrix.smul_apply, pauliXZ_apply,
    Matrix.conjTranspose_apply, diagQ, diagonal_apply, dotProduct, pauliWeight,
    Fin.sum_univ_one, smul_eq_mul, bit]
  norm_num (config := {decide := true}) [ZMod.val_one]
  ring

private lemma evalB (x y : ℂ) :
    shorLaflammeB (diagQ 2) (diagQ 3) x y = x + 17 * y / 7 := by
  simp only [shorLaflammeB, Fintype.sum_prod_type, sum_qubit, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, hermPauli, Matrix.smul_apply, pauliXZ_apply,
    Matrix.conjTranspose_apply, diagQ, diagonal_apply, dotProduct, pauliWeight,
    Fin.sum_univ_one, smul_eq_mul, bit]
  norm_num (config := {decide := true}) [ZMod.val_one]
  ring_nf
  rw [Complex.I_sq]
  ring

-- At the pole of the one-variable substitution both sides are nonzero.
example : shorLaflammeB (diagQ 2) (diagQ 3) 1 (-1 / 3) = 4 / 21 ∧
    shorLaflammeA (diagQ 2) (diagQ 3) 0 (4 / 3) = 2 / 9 := by
  rw [evalB, evalA]
  constructor <;> norm_num

-- The singular line belongs to the theorem's domain even for non-Hermitian inputs.
example {n : ℕ} (U V : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hU : U.trace ≠ 0) (hV : V.trace ≠ 0) (hUV : (U * V).trace ≠ 0) (y : ℂ) :
    2 ^ n * (U * V).trace * shorLaflammeB U V (-3 * y) y =
      U.trace * V.trace * shorLaflammeA U V 0 (-4 * y) := by
  simpa only [show -3 * y + 3 * y = 0 by ring, show -3 * y - y = -4 * y by ring] using
    quantumMacWilliams U V hU hV hUV (-3 * y) y

#print axioms Cslib.CodingTheory.QuantumCode.quantumMacWilliams

end QuantumMacWilliamsTest
