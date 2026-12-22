/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.IndexDiscriminantExamples

open Module

-- For -2 in the rank-one lattice ℤ, the formula detects the nontrivial index, not its sign.
example : (Submodule.span ℤ ({-2} : Set ℤ)).toAddSubgroup.index = 2 := by
  let v : Unit → ℤ := fun _ ↦ -2
  have hv : LinearIndependent ℤ v := linearIndependent_unique_iff.mpr (by decide)
  have h := Algebra.discr_eq_index_sq_mul (Basis.singleton Unit ℤ) _ (Basis.span hv)
  simp only [Basis.coe_span_apply, Algebra.discr_def, Matrix.det_unique, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, Algebra.trace_self_apply, Basis.singleton_apply, mul_one,
    Set.range_unique, v] at h
  nlinarith [Int.natCast_nonneg (Submodule.span ℤ ({-2} : Set ℤ)).toAddSubgroup.index]

-- The zero tuple in rank one is not a finite-index generating family.
example : ¬(Submodule.span ℤ ({0} : Set ℤ)).toAddSubgroup.FiniteIndex := by
  have h := Algebra.finiteIndex_span_iff_discr_ne_zero (Basis.singleton Unit ℤ)
    (by simp [Algebra.discr_def, Matrix.det_unique, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]) (fun _ : Unit ↦ (0 : ℤ))
  simpa [Set.range_unique, Algebra.discr_def, Matrix.det_unique, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply] using h

#print axioms Algebra.discr_eq_index_sq_mul
#print axioms Algebra.finiteIndex_span_iff_discr_ne_zero
#print axioms NumberField.discr_minpoly_eq_index_sq_mul_discr
#print axioms NumberField.adjoin_eq_top_of_squarefree_discr_minpoly
#print axioms NumberField.discr_and_integralClosure_of_cube_sub_self_sub_one
#print axioms NumberField.discr_and_integralClosure_of_cube_add_self_add_one
#print axioms NumberField.discr_and_integralClosure_of_pow_five_sub_self_sub_one
