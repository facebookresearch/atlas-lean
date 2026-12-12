/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Multilinear.MixedTensorChangeOfBasis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for mixed tensor components under a change of basis -/

open Module

-- Scale the underlying basis by 2 in the vector slot and by 3 in the covector slot.
-- The new component is scaled by 2/3, not by 6 or by 3/2.
example (T : (Unit → ℚ) →ₘₗ[ℚ] ((Unit → Dual ℚ ℚ) →ₘₗ[ℚ] ℚ)) :
    let e := Basis.singleton Unit ℚ
    let v := e.unitsSMul (fun _ ↦ Units.mk0 (2 : ℚ) (by norm_num))
    let w := e.unitsSMul (fun _ ↦ Units.mk0 (3 : ℚ) (by norm_num))
    T (fun _ ↦ v ()) (fun _ ↦ w.dualBasis ()) =
      (2 / 3 : ℚ) * T (fun _ ↦ e ()) (fun _ ↦ e.dualBasis ()) := by
  intro e v w
  have h := T.mixedTensor_changeOfBasis (fun _ ↦ e) (fun _ ↦ v) (fun _ ↦ e) (fun _ ↦ w)
    (fun _ ↦ ()) (fun _ ↦ ())
  norm_num [v, w, e, Matrix.inv_subsingleton, Ring.inverse_eq_inv, Basis.toMatrix_apply,
    Basis.unitsSMul_apply, Units.smul_def, Units.val_inv_eq_inv_val] at h ⊢
  exact h

-- With no vector slots, the coefficient for an old covector is in a row, not a column,
-- of the forward change-of-basis matrix.
example {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ} (old new : Basis (Fin n) ℚ V)
    (T : (Empty → ℚ) →ₘₗ[ℚ] ((Unit → Dual ℚ V) →ₘₗ[ℚ] ℚ)) (q : Fin n) :
    T Empty.elim (fun _ ↦ new.dualBasis q) =
      ∑ j : Fin n, new.toMatrix old q j * T Empty.elim (fun _ ↦ old.dualBasis j) := by
  classical
  let e := Basis.singleton Unit ℚ
  have h := T.mixedTensor_changeOfBasis (fun _ ↦ e) (fun _ ↦ e) (fun _ ↦ old) (fun _ ↦ new)
    (fun _ ↦ ()) (fun _ ↦ q)
  have he (x : Empty → ℚ) : x = Empty.elim := Subsingleton.elim _ _
  simp only [he, Fintype.prod_empty, Fintype.prod_unique, Fintype.sum_unique, one_mul] at h
  refine h.trans ?_
  exact Fintype.sum_equiv (Equiv.funUnique Unit (Fin n)) _ _ (fun _ ↦ rfl)
