/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.Module.ScalarRight.AdjointableLaws
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

open scoped ComplexOrder InnerProductSpace InnerProduct

namespace ScalarRightAdjointableSmoke

attribute [local instance] ScalarRight.instNormedAddCommGroup
attribute [local instance] ScalarRight.instComplexModule
attribute [local instance] ScalarRight.instNormedSpace
attribute [local instance] ScalarRight.instOppositeSMul
attribute [local instance] ScalarRight.cStarModule

private def rotate : ℂ →L[ℂ] ℂ :=
  (2 * Complex.I : ℂ) • ContinuousLinearMap.id ℂ ℂ

private def skew : ℂ →L[ℂ] ℂ :=
  (-2 * Complex.I : ℂ) • ContinuousLinearMap.id ℂ ℂ

private def shear : ℂ →L[ℂ] ℂ :=
  (1 + Complex.I : ℂ) • ContinuousLinearMap.id ℂ ℂ

private def vector : ScalarRight ℂ :=
  (WithCStarModule.equiv ℂᵐᵒᵖ ℂ).symm (1 + Complex.I)

private theorem rotate_adjoint : ContinuousLinearMap.adjoint rotate = skew := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff skew rotate).2
  intro x y
  change ⟪(-2 * Complex.I) • x, y⟫_ℂ = ⟪x, (2 * Complex.I) • y⟫_ℂ
  rw [inner_smul_left, inner_smul_right]
  simp [map_ofNat]

example : ScalarRight.equivL ℂ
    (ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ rotate vector) = -2 + 2 * Complex.I := by
  rw [ScalarRight.Adjointable.ofContinuousLinearMap_apply]
  change rotate (1 + Complex.I) = _
  norm_num [rotate, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : ScalarRight.equivL ℂ
    ((ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ rotate).adjointOperator vector) =
      2 - 2 * Complex.I := by
  rw [ScalarRight.Adjointable.ofContinuousLinearMap_adjointOperator,
    ScalarRight.Adjointable.ofContinuousLinearMap_apply, rotate_adjoint]
  change skew (1 + Complex.I) = _
  norm_num [skew, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : ‖ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ rotate‖ = 2 := by
  rw [ScalarRight.Adjointable.norm_ofContinuousLinearMap]
  rw [rotate, norm_smul, ContinuousLinearMap.norm_id]
  norm_num [norm_mul]

example : ScalarRight.equivL ℂ
    (((ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ shear).comp
      (ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ rotate))
        ((WithCStarModule.equiv ℂᵐᵒᵖ ℂ).symm 1)) = -2 + 2 * Complex.I := by
  rw [← ScalarRight.Adjointable.ofContinuousLinearMap_comp,
    ScalarRight.Adjointable.ofContinuousLinearMap_apply]
  change (shear.comp rotate) 1 = _
  norm_num [shear, rotate, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

example : ‖ScalarRight.Adjointable.ofContinuousLinearMap ℂ ℂ
    (0 : ℂ →L[ℂ] ℂ)‖ = 0 := by
  rw [ScalarRight.Adjointable.norm_ofContinuousLinearMap]
  exact norm_zero

end ScalarRightAdjointableSmoke
