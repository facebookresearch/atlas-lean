/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularLeftTensorUnit
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementTor
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectivePresentationDeltaKernel

/-!
# First balanced Tor from a principal left quotient

For a right-regular element `a`, the existing regular left presentation
of `R/Ra` computes the first derived group of the existing balanced tensor.
Its actual connecting map, followed by the regular-left tensor unit,
identifies this group with the additive kernel of `m ↦ (op a) • m`.

The annihilator and its inclusion are the existing opposite-ring APIs.
Every coefficient, original connecting arrow and module universe is
retained; the coefficient needs neither flatness nor a regular scalar action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta MulOpposite

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The native first derived balanced tensor is the original right-action annihilator. -/
def principalLeftTorOneIso (a : R) (ha : IsRightRegular a) :
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
        (leftQuotient.{u, v} R a) ≅ annihilatorGroup Rᵐᵒᵖ (op a) M :=
  projectivePresentationFirstDerivedKernelIso ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
      (leftSequence.{u, v} R a) (leftSequence_shortExact R a ha) ≪≫
    kernel.mapIso (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map
        (leftDifferential.{u, v} R a))
      (AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M))
      (regularLeftTensorUnitIso R M) (regularLeftTensorUnitIso R M)
      (regularLeftTensorUnitIso_differential R M a) ≪≫
    AddCommGrpCat.kernelIsoKer (AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M))

/-- The scalar annihilator reader is the original native connecting map. -/
@[reassoc]
theorem principalLeftTorOneIso_hom_inclusion (a : R) (ha : IsRightRegular a) :
    (principalLeftTorOneIso R M a ha).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) =
      LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence R a)
        (leftSequence_shortExact R a ha) ≫
          ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
            (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom := by
  simp only [principalLeftTorOneIso, Iso.trans_hom, Category.assoc,
    annihilatorInclusion, AddCommGrpCat.kernelIsoKer_hom_comp_subtype,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    projectivePresentationFirstDerivedKernelIso_hom_ι_assoc,
    projectivePresentationDelta, Category.assoc]

/-- The inverse annihilator class has the same original connecting reader. -/
@[reassoc]
theorem principalLeftTorOneIso_inv_connecting (a : R) (ha : IsRightRegular a) :
    (principalLeftTorOneIso R M a ha).inv ≫
        LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence R a)
          (leftSequence_shortExact R a ha) ≫
            ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
              (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom =
      annihilatorInclusion Rᵐᵒᵖ M (op a) := by
  apply (cancel_epi (principalLeftTorOneIso R M a ha).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, principalLeftTorOneIso_hom_inclusion]

/-- An original annihilated right coefficient gives an actual native first left-Tor class. -/
def principalLeftTorOneClass (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
      (leftQuotient.{u, v} R a) :=
  (principalLeftTorOneIso R M a ha).inv ⟨m, hm⟩

/-- The actual class reads as its original annihilated coefficient. -/
theorem principalLeftTorOneClass_read (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (principalLeftTorOneIso R M a ha).hom (principalLeftTorOneClass R M a ha m hm) =
      ⟨m, hm⟩ :=
  ConcreteCategory.congr_hom (principalLeftTorOneIso R M a ha).inv_hom_id ⟨m, hm⟩

/-- Every nonzero original annihilated coefficient has a nonzero native class. -/
theorem principalLeftTorOneClass_ne_zero (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) (hne : m ≠ 0) :
    principalLeftTorOneClass R M a ha m hm ≠ 0 := by
  intro hz
  have h := congrArg (fun x => ((principalLeftTorOneIso R M a ha).hom x).val) hz
  rw [principalLeftTorOneClass_read, map_zero] at h
  exact hne h

/-- Zero has the zero actual first class. -/
@[simp]
theorem principalLeftTorOneClass_zero (a : R) (ha : IsRightRegular a) :
    principalLeftTorOneClass R M a ha 0 (smul_zero (op a)) = 0 :=
  map_zero (principalLeftTorOneIso R M a ha).inv

/-- Addition of original annihilated coefficients is addition of actual first classes. -/
theorem principalLeftTorOneClass_add (a : R) (ha : IsRightRegular a)
    (m n : M) (hm : op a • m = 0) (hn : op a • n = 0) :
    principalLeftTorOneClass R M a ha (m + n) (by rw [smul_add, hm, hn, add_zero]) =
      principalLeftTorOneClass R M a ha m hm + principalLeftTorOneClass R M a ha n hn :=
  map_add (principalLeftTorOneIso R M a ha).inv ⟨m, hm⟩ ⟨n, hn⟩

/-- Negating the coefficient negates its actual first class. -/
theorem principalLeftTorOneClass_neg (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    principalLeftTorOneClass R M a ha (-m) (by rw [smul_neg, hm, neg_zero]) =
      -principalLeftTorOneClass R M a ha m hm :=
  map_neg (principalLeftTorOneIso R M a ha).inv ⟨m, hm⟩

/-- Native right-linear coefficient maps intertwine the connecting-normalized annihilator reader. -/
@[reassoc]
theorem principalLeftTorOneIso_coefficient (a : R) (ha : IsRightRegular a)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
        (leftQuotient.{u, v} R a) ≫ (principalLeftTorOneIso R M' a ha).hom =
      (principalLeftTorOneIso R M a ha).hom ≫ annihilatorMap Rᵐᵒᵖ (op a) g := by
  let α := (ModuleCat.BalancedTensor.groupBifunctor R).map g
  let S := leftSequence.{u, v} R a
  let hS := leftSequence_shortExact R a ha
  have hd := projectivePresentationDelta_coefficient
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS α
  have hu := regularLeftTensorUnitIso_coefficient R M g
  apply (cancel_mono (annihilatorInclusion Rᵐᵒᵖ M' (op a))).1
  simp only [Category.assoc, principalLeftTorOneIso_hom_inclusion,
    annihilatorInclusion_naturality]
  change (α.leftDerived 1).app S.X₃ ≫
      (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') S hS ≫
        (regularLeftTensorUnitIso R M').hom) =
    (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
      (regularLeftTensorUnitIso R M).hom) ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g
  calc
    _ = projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
        α.app S.X₁ ≫ (regularLeftTensorUnitIso R M').hom := by
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ (regularLeftTensorUnitIso R M').hom) hd
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => projectivePresentationDelta
          ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫ t) hu

/-- The actual native coefficient transformation retains the original first left-Tor class. -/
theorem principalLeftTorOneClass_coefficient (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
        (leftQuotient.{u, v} R a) (principalLeftTorOneClass R M a ha m hm) =
      principalLeftTorOneClass R M' a ha (g.hom m)
        (by rw [← g.hom.map_smul, hm, map_zero]) := by
  apply (AddCommGrpCat.mono_iff_injective (principalLeftTorOneIso R M' a ha).hom).1
    (by infer_instance)
  rw [principalLeftTorOneClass_read]
  have h := ConcreteCategory.congr_hom (principalLeftTorOneIso_coefficient R M a ha g)
    (principalLeftTorOneClass R M a ha m hm)
  simpa only [AddCommGrpCat.comp_apply, principalLeftTorOneClass_read, annihilatorMap] using h

/-- The actual unit-normalized connecting arrow reads an original annihilator class. -/
theorem principalLeftTorOneClass_connecting (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence R a)
      (leftSequence_shortExact R a ha) ≫
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
          (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom)
      (principalLeftTorOneClass R M a ha m hm) = m := by
  have h := ConcreteCategory.congr_hom (principalLeftTorOneIso_hom_inclusion R M a ha)
    (principalLeftTorOneClass R M a ha m hm)
  simpa only [AddCommGrpCat.comp_apply, principalLeftTorOneClass_read,
    annihilatorInclusion] using h.symm

end ModuleCat.RegularElement
