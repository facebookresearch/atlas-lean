/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# A lifted tensor augmentation with nonflat coefficients

The coefficient is a universe-one lift of ZMod6. A trivial projective resolution of the
integer target has a tensor augmentation whose degree-zero value is the actual lifted pure
tensor. Its tensor-unitor detector takes the value three, and the augmentation is a
quasi-isomorphism because the target and resolution terms are flat; the coefficient need not be.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.ProjectiveFlatTargetTensor
private abbrev M0 := ULift.{1} (ZMod 6)
private abbrev X0 := ℤ
private abbrev X : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} X0)
private abbrev P := CategoryTheory.ProjectiveResolution.self X
private abbrev τ := ModuleCat.originalTargetCoefficientAugmentation ℤ M0 X0 P
private abbrev m : M0 := ULift.up (3 : ZMod 6)
private abbrev point : (ModuleCat.projectiveCoefficientComplex ℤ (ModuleCat.of ℤ M0) P).X 0 :=
  m ⊗ₜ[ℤ] (ULift.up (7 : ℤ))

example : τ.f 0 =
    ((ModuleCat.tensorBifunctorAt ℤ).obj (ModuleCat.of ℤ M0)).map (P.π.f 0) ≫
      (ModuleCat.originalTargetTensorIso ℤ M0 X0).hom :=
  ModuleCat.originalTargetCoefficientAugmentation_f_zero ℤ M0 X0 P

example : (τ.f 0).hom point = ULift.up (m ⊗ₜ[ℤ] (7 : ℤ)) := by
  rw [ModuleCat.originalTargetCoefficientAugmentation_f_zero]
  change (ModuleCat.originalTargetTensorIso ℤ M0 X0).hom.hom
    (m ⊗ₜ[ℤ] (ULift.up (7 : ℤ))) = _
  exact ModuleCat.originalTargetTensorIso_tmul ℤ M0 X0 m 7

example : (TensorProduct.rid ℤ M0 ((τ.f 0).hom point).down).down = (3 : ZMod 6) := by
  rw [ModuleCat.originalTargetCoefficientAugmentation_f_zero]
  change (TensorProduct.rid ℤ M0
    ((ModuleCat.originalTargetTensorIso ℤ M0 X0).hom.hom
      (m ⊗ₜ[ℤ] (ULift.up (7 : ℤ)))).down).down = _
  rw [ModuleCat.originalTargetTensorIso_tmul]
  simp only [ULift.down_up, TensorProduct.rid_tmul]
  change ((7 : ℤ) • (3 : ZMod 6)) = (3 : ZMod 6)
  simp only [zsmul_eq_mul]
  decide

example : QuasiIso τ := inferInstance

end MathlibExtTest.ProjectiveFlatTargetTensor
