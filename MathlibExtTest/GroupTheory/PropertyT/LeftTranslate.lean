/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.LeftTranslate

import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Tests for left translation of functions on a finite group

Evaluation, the order reversal of products, the domain-action form, and the `L²` norm identities,
on the symmetric group of `Fin 3`.
-/

open MathlibExt.GroupTheory.PropertyT

namespace MathlibExtTest.GroupTheory.PropertyT.LeftTranslate

/-- Translating by `s` and evaluating at the identity gives the value at `s`. -/
example (s : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℝ) : leftTranslate s f 1 = f s := by
  simp

/-- `leftTranslate` reverses products. -/
example (s u : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℝ) :
    leftTranslate (s * u) f = leftTranslate u (leftTranslate s f) :=
  leftTranslate_mul s u f

/-- Left translation is Mathlib's domain action. -/
example (s : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℝ) :
    leftTranslate s f = DomMulAct.mk s • f :=
  leftTranslate_eq_domMulAct_smul s f

/-- Left translation preserves the `L²` norm. -/
example (s : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℝ) :
    ‖WithLp.toLp 2 (leftTranslate s f)‖ = ‖WithLp.toLp 2 f‖ :=
  norm_toLp_leftTranslate s f

/-- The displacement by `s⁻¹` equals the displacement by `s`. -/
example (s : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℝ) :
    ‖WithLp.toLp 2 (leftTranslate s⁻¹ f - f)‖ = ‖WithLp.toLp 2 (leftTranslate s f - f)‖ :=
  norm_toLp_leftTranslate_inv_sub s f

/-- The squared `L²` norm of the constant function `1` on `Fin 3` is `3`. -/
example : ‖WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))‖ ^ 2 = 3 := by
  rw [sq_norm_toLp_eq_sum_sq]
  simp

end MathlibExtTest.GroupTheory.PropertyT.LeftTranslate

end
