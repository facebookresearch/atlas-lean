/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.PrincipalLeftTorPresentationMap
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalTorResolution

/-!
# Scalar readers of actual left principal tensor resolutions

Every supplied projective resolution of the original left quotient has
the same first scalar-annihilator reader. It retains the existing native
connecting-kernel comparison and the original regular-left tensor unit.
Actual compatible complex maps carry the class of `m` to the class of
`(op r) • m`; identity lifts and coefficient transformations preserve
the original class. No new resolution or derived-functor construction is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The native supplied-resolution equivalence followed by the actual left scalar reader. -/
def leftTorResolutionOneIso (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    leftTorResolutionGroup R M a P 1 ≅ annihilatorGroup Rᵐᵒᵖ (op a) M :=
  (P.isoLeftDerivedObj ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1).symm ≪≫
    principalLeftTorOneIso R M a ha

/-- This reader is exactly the existing connecting-kernel comparison followed by the scalar unit. -/
theorem leftTorResolutionOneIso_hom_kernel (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    (leftTorResolutionOneIso R M a ha P).hom =
      (leftTorResolutionKernelIso R M a ha P).hom ≫
        (kernel.mapIso (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map
            (leftDifferential.{u, v} R a))
          (AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M))
          (regularLeftTensorUnitIso R M) (regularLeftTensorUnitIso R M)
          (regularLeftTensorUnitIso_differential R M a)).hom ≫
            (AddCommGrpCat.kernelIsoKer
              (AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op a) M))).hom := by
  simp only [leftTorResolutionOneIso, leftTorResolutionKernelIso,
    chosenProjectivePresentationKernelIso, principalLeftTorOneIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- The supplied model retains the actual original connecting reader. -/
@[reassoc]
theorem leftTorResolutionOneIso_hom_inclusion (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    (leftTorResolutionOneIso R M a ha P).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op a) =
      (P.isoLeftDerivedObj ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1).inv ≫
        LDdelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 0 (leftSequence R a)
          (leftSequence_shortExact R a ha) ≫
            ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).fromLeftDerivedZero.app
              (leftRegular.{u, v} R) ≫ (regularLeftTensorUnitIso R M).hom := by
  simp only [leftTorResolutionOneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    principalLeftTorOneIso_hom_inclusion]

/-- The original annihilated coefficient class in the actual tensor homology of a supplied model. -/
def leftTorResolutionClass (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m : M) (hm : op a • m = 0) :
    leftTorResolutionGroup R M a P 1 :=
  (P.isoLeftDerivedObj ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1).hom
    (principalLeftTorOneClass R M a ha m hm)

/-- The actual supplied model class reads as the same original coefficient. -/
theorem leftTorResolutionClass_read (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m : M) (hm : op a • m = 0) :
    (leftTorResolutionOneIso R M a ha P).hom (leftTorResolutionClass R M a ha P m hm) =
      ⟨m, hm⟩ := by
  let E := P.isoLeftDerivedObj ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1
  have h := ConcreteCategory.congr_hom E.hom_inv_id (principalLeftTorOneClass R M a ha m hm)
  change (principalLeftTorOneIso R M a ha).hom
    (E.inv (E.hom (principalLeftTorOneClass R M a ha m hm))) = _
  rw [h, principalLeftTorOneClass_read]

/-- Nonzero annihilated coefficients remain nonzero in every supplied native model. -/
theorem leftTorResolutionClass_ne_zero (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (m : M) (hm : op a • m = 0)
    (hne : m ≠ 0) : leftTorResolutionClass R M a ha P m hm ≠ 0 := by
  intro hz
  have h := congrArg (fun x => ((leftTorResolutionOneIso R M a ha P).hom x).val) hz
  rw [leftTorResolutionClass_read, map_zero] at h
  exact hne h

/-- Zero has the zero actual supplied-resolution class. -/
@[simp]
theorem leftTorResolutionClass_zero (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    leftTorResolutionClass R M a ha P 0 (smul_zero (op a)) = 0 := by
  rw [leftTorResolutionClass, principalLeftTorOneClass_zero, map_zero]

/-- Every actual compatible presentation lift preserves the scalar-annihilator reader. -/
@[reassoc]
theorem leftTorResolutionOneIso_naturality (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h)) :
    resolutionHomologyMap ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) P Q φ.hom 1 ≫
        (leftTorResolutionOneIso R M b hb Q).hom =
      (leftTorResolutionOneIso R M a ha P).hom ≫
        principalAnnihilatorPresentationMap Rᵐᵒᵖ M (op a) (op b) (op r) (op s)
          (leftPresentation_op_condition R a b r s h).symm := by
  have hc : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ leftQuotientMap R a b r s h := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  simp only [leftTorResolutionOneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality_assoc
    (leftQuotientMap R a b r s h) P Q φ.hom hc
      ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1,
    principalLeftTorPresentationMap_annihilator R M a b r s h ha hb]

/-- Actual compatible model maps carry the first class by right multiplication by `r`. -/
theorem leftTorResolutionMap_class (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h))
    (m : M) (hm : op a • m = 0) :
    resolutionHomologyMap ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) P Q φ.hom 1
        (leftTorResolutionClass R M a ha P m hm) =
      leftTorResolutionClass R M b hb Q (op r • m)
        (principalLeftPresentation_right_smul_zero R M a b r s h m hm) := by
  apply (AddCommGrpCat.mono_iff_injective (leftTorResolutionOneIso R M b hb Q).hom).1
    (by infer_instance)
  rw [leftTorResolutionClass_read]
  have hh := ConcreteCategory.congr_hom
    (leftTorResolutionOneIso_naturality R M a b r s h ha hb P Q φ)
      (leftTorResolutionClass R M a ha P m hm)
  simpa only [AddCommGrpCat.comp_apply, leftTorResolutionClass_read,
    principalAnnihilatorPresentationMap_apply] using hh

/-- Every native identity lift carries the same original class between the supplied models. -/
theorem leftTorResolutionMap_identity_class (a : R) (ha : IsRightRegular a)
    (P Q : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P Q (𝟙 _)) (m : M) (hm : op a • m = 0) :
    resolutionHomologyMap ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) P Q φ.hom 1
        (leftTorResolutionClass R M a ha P m hm) =
      leftTorResolutionClass R M a ha Q m hm := by
  have hc : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 _ := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _) P Q φ.hom hc
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1
  simp only [Functor.map_id, Category.id_comp] at h
  exact (ConcreteCategory.congr_hom h (principalLeftTorOneClass R M a ha m hm)).symm

/-- The actual native coefficient map of a supplied left tensor complex preserves its reader. -/
@[reassoc]
theorem leftTorResolutionOneIso_coefficient (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((ModuleCat.BalancedTensor.groupBifunctor R).map g)
          (.down ℕ)).app P.complex) 1 ≫ (leftTorResolutionOneIso R M' a ha P).hom =
      (leftTorResolutionOneIso R M a ha P).hom ≫ annihilatorMap Rᵐᵒᵖ (op a) g := by
  let α := (ModuleCat.BalancedTensor.groupBifunctor R).map g
  have h := P.leftDerived_app_eq α 1
  have hc := congrArg
    (fun t => (P.isoLeftDerivedObj ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) 1).inv ≫ t) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hc
  simp only [leftTorResolutionOneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, hc.symm, Category.assoc, principalLeftTorOneIso_coefficient R M a ha g]

end ModuleCat.RegularElement
