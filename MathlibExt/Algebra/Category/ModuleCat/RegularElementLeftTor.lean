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
        (leftQuotient.{u, v} R a) ≅ annihilatorGroup Rᵐᵒᵖ (op a) M := by
  let F := (ModuleCat.BalancedTensor.groupBifunctor R).obj M
  let S := leftSequence.{u, v} R a
  let hS := leftSequence_shortExact R a ha
  let A : AddCommGrpCat.{max u v} := coefficientGroup Rᵐᵒᵖ M
  let e₁ : F.obj S.X₁ ≅ A := regularLeftTensorUnitIso R M
  let e₂ : F.obj S.X₂ ≅ A := regularLeftTensorUnitIso R M
  let d : A ⟶ A := AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M)
  have he : F.map S.f ≫ e₂.hom = e₁.hom ≫ d := by
    change F.map (leftDifferential.{u, v} R a) ≫
        (regularLeftTensorUnitIso R M).hom =
      (regularLeftTensorUnitIso R M).hom ≫
        AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M)
    exact regularLeftTensorUnitIso_differential R M a
  letI : Projective S.X₁ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  letI : Projective S.X₂ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  exact projectivePresentationFirstDerivedKernelIso F S hS ≪≫
    kernel.mapIso (F.map S.f) d e₁ e₂ he ≪≫ AddCommGrpCat.kernelIsoKer d

/-- The scalar annihilator reader is the original native connecting map. -/
@[reassoc]
theorem principalLeftTorOneIso_hom_inclusion (a : R) (ha : IsRightRegular a) :
    (principalLeftTorOneIso R M a ha).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) =
      LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence.{u, v} R a)
        (leftSequence_shortExact R a ha) ≫
          ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
            (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom := by
  let F := (ModuleCat.BalancedTensor.groupBifunctor R).obj M
  let S := leftSequence.{u, v} R a
  let hS := leftSequence_shortExact R a ha
  let A : AddCommGrpCat.{max u v} := coefficientGroup Rᵐᵒᵖ M
  let e₁ : F.obj S.X₁ ≅ A := regularLeftTensorUnitIso R M
  let e₂ : F.obj S.X₂ ≅ A := regularLeftTensorUnitIso R M
  let d : A ⟶ A := AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M)
  have he : F.map S.f ≫ e₂.hom = e₁.hom ≫ d := by
    change F.map (leftDifferential.{u, v} R a) ≫
        (regularLeftTensorUnitIso R M).hom =
      (regularLeftTensorUnitIso R M).hom ≫
        AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M)
    exact regularLeftTensorUnitIso_differential R M a
  letI : Projective S.X₁ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  letI : Projective S.X₂ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  let P := projectivePresentationFirstDerivedKernelIso F S hS
  let B := kernel.mapIso (F.map S.f) d e₁ e₂ he
  let C := AddCommGrpCat.kernelIsoKer d
  have hC : C.hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) = kernel.ι d := by
    simpa only [C, d, annihilatorInclusion] using
      AddCommGrpCat.kernelIsoKer_hom_comp_subtype d
  have hB : B.hom ≫ kernel.ι d = kernel.ι (F.map S.f) ≫ e₁.hom := by
    simp only [B, kernel.mapIso_hom, kernel.map, kernel.lift_ι]
  have hP : P.hom ≫ kernel.ι (F.map S.f) = projectivePresentationDelta F S hS :=
    projectivePresentationFirstDerivedKernelIso_hom_ι F S hS
  change (P ≪≫ B ≪≫ C).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) =
    LDdelta F 0 S hS ≫ F.fromLeftDerivedZero.app S.X₁ ≫ e₁.hom
  calc
    _ = P.hom ≫ B.hom ≫ C.hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) := by
      simp only [Iso.trans_hom, Category.assoc]
    _ = P.hom ≫ B.hom ≫ kernel.ι d :=
      congrArg (fun f => P.hom ≫ B.hom ≫ f) hC
    _ = P.hom ≫ kernel.ι (F.map S.f) ≫ e₁.hom :=
      congrArg (fun f => P.hom ≫ f) hB
    _ = (P.hom ≫ kernel.ι (F.map S.f)) ≫ e₁.hom :=
      (Category.assoc _ _ _).symm
    _ = projectivePresentationDelta F S hS ≫ e₁.hom :=
      congrArg (fun f => f ≫ e₁.hom) hP
    _ = _ := by simp only [projectivePresentationDelta, Category.assoc]

/-- The inverse annihilator class has the same original connecting reader. -/
@[reassoc]
theorem principalLeftTorOneIso_inv_connecting (a : R) (ha : IsRightRegular a) :
    (principalLeftTorOneIso R M a ha).inv ≫
        LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence.{u, v} R a)
          (leftSequence_shortExact R a ha) ≫
            ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
              (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom =
      annihilatorInclusion Rᵐᵒᵖ M (op a) := by
  calc
    _ = (principalLeftTorOneIso R M a ha).inv ≫
        ((principalLeftTorOneIso R M a ha).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a)) :=
      congrArg (fun f => (principalLeftTorOneIso R M a ha).inv ≫ f)
        (principalLeftTorOneIso_hom_inclusion R M a ha).symm
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- An original annihilated right coefficient gives an actual native first left-Tor class. -/
def principalLeftTorOneClass (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
      (leftQuotient.{u, v} R a) :=
  (principalLeftTorOneIso R M a ha).inv ⟨m, hm⟩

/-- The actual class reads as its original annihilated coefficient. -/
theorem principalLeftTorOneClass_read (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (principalLeftTorOneIso R M a ha).hom.hom
        (principalLeftTorOneClass R M a ha m hm) = ⟨m, hm⟩ := by
  let A := annihilatorGroup Rᵐᵒᵖ (op a) M
  let e := principalLeftTorOneIso R M a ha
  let x : A := ⟨m, hm⟩
  have h := congrArg (fun f : A ⟶ A => f.hom x) e.inv_hom_id
  change e.hom.hom (e.inv.hom x) = x at h
  change e.hom.hom (e.inv.hom x) = x
  exact h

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
  map_zero (principalLeftTorOneIso R M a ha).inv.hom

/-- Addition of original annihilated coefficients is addition of actual first classes. -/
theorem principalLeftTorOneClass_add (a : R) (ha : IsRightRegular a)
    (m n : M) (hm : op a • m = 0) (hn : op a • n = 0) :
    principalLeftTorOneClass R M a ha (m + n) (by rw [smul_add, hm, hn, add_zero]) =
      principalLeftTorOneClass R M a ha m hm + principalLeftTorOneClass R M a ha n hn :=
  map_add (principalLeftTorOneIso R M a ha).inv.hom ⟨m, hm⟩ ⟨n, hn⟩

/-- Negating the coefficient negates its actual first class. -/
theorem principalLeftTorOneClass_neg (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    principalLeftTorOneClass R M a ha (-m) (by rw [smul_neg, hm, neg_zero]) =
      -principalLeftTorOneClass R M a ha m hm :=
  map_neg (principalLeftTorOneIso R M a ha).inv.hom ⟨m, hm⟩

/-- Native right-linear coefficient maps intertwine the connecting-normalized annihilator reader. -/
@[reassoc]
theorem principalLeftTorOneIso_coefficient (a : R) (ha : IsRightRegular a)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
        (leftQuotient.{u, v} R a) ≫ (principalLeftTorOneIso R M' a ha).hom =
      (principalLeftTorOneIso R M a ha).hom ≫ annihilatorMap Rᵐᵒᵖ (op a) g := by
  let α : ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) ⟶
      ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') :=
    (ModuleCat.BalancedTensor.groupBifunctor R).map g
  let S := leftSequence.{u, v} R a
  let hS := leftSequence_shortExact R a ha
  letI : Projective S.X₁ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  letI : Projective S.X₂ := by
    change Projective (leftRegular.{u, v} R)
    infer_instance
  have hd : (α.leftDerived 1).app S.X₃ ≫
      projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') S hS =
    projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
      α.app S.X₁ :=
    projectivePresentationDelta_coefficient
      ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS α
  have hu : α.app S.X₁ ≫ (regularLeftTensorUnitIso R M').hom =
      (regularLeftTensorUnitIso R M).hom ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g :=
    regularLeftTensorUnitIso_coefficient R M g
  have hc : (α.leftDerived 1).app S.X₃ ≫
      (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') S hS ≫
        (regularLeftTensorUnitIso R M').hom) =
    (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
      (regularLeftTensorUnitIso R M).hom) ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g := by
    calc
      _ = ((α.leftDerived 1).app S.X₃ ≫
        projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') S hS) ≫
          (regularLeftTensorUnitIso R M').hom := (Category.assoc _ _ _).symm
      _ = (projectivePresentationDelta
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫ α.app S.X₁) ≫
          (regularLeftTensorUnitIso R M').hom :=
        congrArg (fun f :
          (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj S.X₃ ⟶
            ((ModuleCat.BalancedTensor.groupBifunctor R).obj M').obj S.X₁ =>
              f ≫ (regularLeftTensorUnitIso R M').hom) hd
      _ = projectivePresentationDelta
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
          (α.app S.X₁ ≫ (regularLeftTensorUnitIso R M').hom) := Category.assoc _ _ _
      _ = projectivePresentationDelta
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
          ((regularLeftTensorUnitIso R M).hom ≫
            (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g) :=
        congrArg (fun f : ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).obj S.X₁ ⟶
          coefficientGroup Rᵐᵒᵖ M' => projectivePresentationDelta
            ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫ f) hu
      _ = _ := (Category.assoc _ _ _).symm
  apply (cancel_mono (annihilatorInclusion Rᵐᵒᵖ M' (op a))).1
  simp only [Category.assoc, principalLeftTorOneIso_hom_inclusion,
    principalLeftTorOneIso_hom_inclusion_assoc, annihilatorInclusion_naturality]
  change (α.leftDerived 1).app S.X₃ ≫
      (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M') S hS ≫
        (regularLeftTensorUnitIso R M').hom) =
    (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) S hS ≫
      (regularLeftTensorUnitIso R M).hom) ≫
        (forget₂ (ModuleCat.{max u v} Rᵐᵒᵖ) AddCommGrpCat.{max u v}).map g
  exact hc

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
  change (principalLeftTorOneIso R M' a ha).hom
      ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
        (leftQuotient.{u, v} R a) (principalLeftTorOneClass R M a ha m hm)) =
    annihilatorMap Rᵐᵒᵖ (op a) g
      ((principalLeftTorOneIso R M a ha).hom (principalLeftTorOneClass R M a ha m hm)) at h
  calc
    _ = annihilatorMap Rᵐᵒᵖ (op a) g
        ((principalLeftTorOneIso R M a ha).hom (principalLeftTorOneClass R M a ha m hm)) := h
    _ = annihilatorMap Rᵐᵒᵖ (op a) g ⟨m, hm⟩ :=
      congrArg (fun x => annihilatorMap Rᵐᵒᵖ (op a) g x)
        (principalLeftTorOneClass_read R M a ha m hm)
    _ = _ := rfl

/-- The actual unit-normalized connecting arrow reads an original annihilator class. -/
theorem principalLeftTorOneClass_connecting (a : R) (ha : IsRightRegular a)
    (m : M) (hm : op a • m = 0) :
    (LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence.{u, v} R a)
      (leftSequence_shortExact R a ha) ≫
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
          (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom)
      (principalLeftTorOneClass R M a ha m hm) = m := by
  have h := ConcreteCategory.congr_hom (principalLeftTorOneIso_hom_inclusion R M a ha)
    (principalLeftTorOneClass R M a ha m hm)
  change annihilatorInclusion Rᵐᵒᵖ M (op a)
      ((principalLeftTorOneIso R M a ha).hom (principalLeftTorOneClass R M a ha m hm)) =
    (LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence.{u, v} R a)
      (leftSequence_shortExact R a ha) ≫
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
          (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom)
      (principalLeftTorOneClass R M a ha m hm) at h
  calc
    _ = annihilatorInclusion Rᵐᵒᵖ M (op a)
        ((principalLeftTorOneIso R M a ha).hom (principalLeftTorOneClass R M a ha m hm)) :=
      h.symm
    _ = annihilatorInclusion Rᵐᵒᵖ M (op a) ⟨m, hm⟩ :=
      congrArg (fun x => annihilatorInclusion Rᵐᵒᵖ M (op a) x)
        (principalLeftTorOneClass_read R M a ha m hm)
    _ = m := rfl

end ModuleCat.RegularElement
