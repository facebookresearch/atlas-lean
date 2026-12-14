/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ChosenProjectivePresentation
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtPresentation
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtNaturality

/-!
# Actual balanced tensor homology of arbitrary principal projective resolutions

Every supplied projective resolution has the native first-Tor annihilator
reader and the same original connecting class. Actual compatible complex
comparisons and coefficient maps intertwine this reader; their output
does not depend on a lift choice. Higher mapped homology is zero without
coefficient flatness.

The existing balanced partial functor on left modules also has vanishing
higher homology and a first connecting-kernel reader for the actual left
principal presentation. All functors and resolutions are inherited native
objects; ring and coefficient carriers remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (N : ModuleCat.{max u v} R)

/-- The existing balanced tensor homology of the supplied native principal right resolution. -/
abbrev rightTorResolutionGroup (a : R) (P : ProjectiveResolution (quotient.{u, v} R a))
    (n : ℕ) : AddCommGrpCat.{max u v} :=
  (((rightTensorGroup.{u, v} R N).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n

/-- The native resolution equivalence retains the original connecting-normalized annihilator. -/
def rightTorResolutionOneIso (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) :
    rightTorResolutionGroup R N a P 1 ≅ annihilatorGroup R a N :=
  (P.isoLeftDerivedObj (rightTensorGroup.{u, v} R N) 1).symm ≪≫
    principalRightTorOneIso.{u, v} R N a ha

/-- The original annihilated coefficient class in the actual mapped homology of any resolution. -/
def rightTorResolutionClass (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : N) (hn : a • n = 0) :
    rightTorResolutionGroup R N a P 1 :=
  (P.isoLeftDerivedObj (rightTensorGroup.{u, v} R N) 1).hom
    (principalRightTorOneClass.{u, v} R N a ha n hn)

/-- The native model class retains the same original coefficient annihilator reader. -/
theorem rightTorResolutionClass_read (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : N) (hn : a • n = 0) :
    (rightTorResolutionOneIso R N a ha P).hom (rightTorResolutionClass R N a ha P n hn) =
      ⟨n, hn⟩ := by
  let E := P.isoLeftDerivedObj (rightTensorGroup.{u, v} R N) 1
  have h := ConcreteCategory.congr_hom E.hom_inv_id
    (principalRightTorOneClass.{u, v} R N a ha n hn)
  change (principalRightTorOneIso R N a ha).hom
    (E.inv (E.hom (principalRightTorOneClass R N a ha n hn))) = _
  rw [h]
  exact principalRightTorOneClass_read R N a ha n hn

/-- Zero has the zero actual balanced model class in every supplied resolution. -/
@[simp]
theorem rightTorResolutionClass_zero (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) :
    rightTorResolutionClass R N a ha P 0 (smul_zero a) = 0 := by
  rw [rightTorResolutionClass, principalRightTorOneClass_zero, map_zero]

/-- The actual native homology map of a supplied compatible resolution comparison. -/
def rightTorResolutionMap {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    {f : quotient.{u, v} R a ⟶ quotient.{u, v} R b} (φ : ProjectiveResolution.Hom P Q f) :
    rightTorResolutionGroup R N a P 1 ⟶ rightTorResolutionGroup R N b Q 1 :=
  resolutionHomologyMap (rightTensorGroup.{u, v} R N) P Q φ.hom 1

/-- Every actual identity lift carries the original Tor class between the two supplied models. -/
theorem rightTorResolutionMap_identity_class (a : R) (ha : IsLeftRegular a)
    (P Q : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P Q (𝟙 _)) (n : N) (hn : a • n = 0) :
    rightTorResolutionMap R N P Q φ (rightTorResolutionClass R N a ha P n hn) =
      rightTorResolutionClass R N a ha Q n hn := by
  have hc : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 _ := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 _) P Q φ.hom hc
    (rightTensorGroup R N) 1
  simp only [Functor.map_id, Category.id_comp] at h
  exact (ConcreteCategory.congr_hom h (principalRightTorOneClass R N a ha n hn)).symm

/-- Actual lifted right-quotient maps keep the first-scalar annihilator reader. -/
@[reassoc]
theorem rightTorResolutionOneIso_naturality (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h.symm)) :
    rightTorResolutionMap R N P Q φ ≫ (rightTorResolutionOneIso R N b hb Q).hom =
      (rightTorResolutionOneIso R N a ha P).hom ≫
        principalAnnihilatorPresentationMap R N a b r s h.symm := by
  have hc : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ principalQuotientMap R a b r s h.symm := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  simp only [rightTorResolutionMap, rightTorResolutionOneIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← ProjectiveResolution.isoLeftDerivedObj_inv_naturality_assoc
    (principalQuotientMap R a b r s h.symm) P Q φ.hom hc (rightTensorGroup R N) 1,
    principalRightTorPresentationMap_annihilator R N a b r s h.symm ha hb]

/-- Actual comparison classes retain the same original first-scalar coefficient. -/
theorem rightTorResolutionMap_class (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h.symm))
    (n : N) (hn : a • n = 0) :
    rightTorResolutionMap R N P Q φ (rightTorResolutionClass R N a ha P n hn) =
      rightTorResolutionClass R N b hb Q (r • n)
        (principalPresentation_smul_zero R N a b r s h.symm n hn) := by
  apply (AddCommGrpCat.mono_iff_injective (rightTorResolutionOneIso R N b hb Q).hom).1
    (by infer_instance)
  rw [rightTorResolutionClass_read]
  have hh := ConcreteCategory.congr_hom
    (rightTorResolutionOneIso_naturality R N a b r s h ha hb P Q φ)
      (rightTorResolutionClass R N a ha P n hn)
  simpa only [AddCommGrpCat.comp_apply, rightTorResolutionClass_read,
    principalAnnihilatorPresentationMap_apply] using hh

/-- Different compatible lifts of the same quotient map induce equal native tensor homology maps. -/
theorem rightTorResolutionMap_eq_of_same_lift {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    {f : quotient.{u, v} R a ⟶ quotient.{u, v} R b} (φ ψ : ProjectiveResolution.Hom P Q f) :
    rightTorResolutionMap R N P Q φ = rightTorResolutionMap R N P Q ψ := by
  apply resolutionHomologyMap_eq_of_same_lift (rightTensorGroup R N) f P Q φ.hom ψ.hom
  · simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  · simpa only [ChainComplex.single₀_map_f_zero] using ψ.hom_f_zero_comp_π_f_zero

/-- Actual higher balanced tensor homology vanishes for every supplied projective resolution. -/
theorem isZero_rightTorResolution_succ_succ (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : ℕ) :
    IsZero (rightTorResolutionGroup R N a P (n + 2)) :=
  (isZero_principalRightTensor_leftDerived_succ_succ R N a ha n).of_iso
    (P.isoLeftDerivedObj (rightTensorGroup.{u, v} R N) (n + 2)).symm

/-- Higher exactness holds in the actual mapped complex independently of resolution choice. -/
theorem exactAt_rightTensorResolution_succ_succ (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : ℕ) :
    (((rightTensorGroup.{u, v} R N).mapHomologicalComplex (.down ℕ)).obj P.complex).ExactAt
      (n + 2) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (isZero_rightTorResolution_succ_succ R N a ha P n)

/-- The native coefficient transformation on the actual mapped supplied resolution. -/
def rightTorResolutionCoefficientMap (a : R) (P : ProjectiveResolution (quotient.{u, v} R a))
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    rightTorResolutionGroup R N a P 1 ⟶ rightTorResolutionGroup R N' a P 1 :=
  HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g)
      (.down ℕ)).app P.complex) 1

/-- Actual model coefficient maps intertwine the same connecting-normalized annihilator. -/
@[reassoc]
theorem rightTorResolutionOneIso_coefficient (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    rightTorResolutionCoefficientMap R N a P g ≫ (rightTorResolutionOneIso R N' a ha P).hom =
      (rightTorResolutionOneIso R N a ha P).hom ≫ annihilatorMap R a g := by
  let α := (ModuleCat.BalancedTensor.groupBifunctor R).flip.map g
  have h := P.leftDerived_app_eq α 1
  have hc := congrArg (fun t => (P.isoLeftDerivedObj (rightTensorGroup R N) 1).inv ≫ t) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hc
  simp only [rightTorResolutionCoefficientMap, rightTorResolutionOneIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, hc.symm, Category.assoc,
    principalRightTorOneIso_coefficient R N a ha g]

/-- Actual coefficient maps on a supplied tensor resolution retain the original class. -/
theorem rightTorResolutionCoefficientMap_class (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : N) (hn : a • n = 0)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    rightTorResolutionCoefficientMap R N a P g (rightTorResolutionClass R N a ha P n hn) =
      rightTorResolutionClass R N' a ha P (g.hom n)
        (by rw [← g.hom.map_smul, hn, map_zero]) := by
  apply (AddCommGrpCat.mono_iff_injective (rightTorResolutionOneIso R N' a ha P).hom).1
    (by infer_instance)
  rw [rightTorResolutionClass_read]
  have h := ConcreteCategory.congr_hom (rightTorResolutionOneIso_coefficient R N a ha P g)
    (rightTorResolutionClass R N a ha P n hn)
  simpa only [AddCommGrpCat.comp_apply, rightTorResolutionClass_read, annihilatorMap] using h

section Left

variable (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- Actual homology of the existing left-variable balanced tensor on a supplied left resolution. -/
abbrev leftTorResolutionGroup (a : R) (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (n : ℕ) : AddCommGrpCat.{max u v} :=
  ((((ModuleCat.BalancedTensor.groupBifunctor R).obj M).mapHomologicalComplex (.down ℕ)).obj
    P.complex).homology n

/-- The actual left projective presentation gives the native first connecting-kernel reader. -/
def leftTorResolutionKernelIso (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    leftTorResolutionGroup R M a P 1 ≅
      kernel (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map
        (leftDifferential.{u, v} R a)) := by
  haveI : Projective (leftRegular.{u, v} R) := by
    change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
      (rightRegular.{u, v} Rᵐᵒᵖ))
    infer_instance
  exact chosenProjectivePresentationKernelIso ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
    (leftSequence.{u, v} R a) (leftSequence_shortExact R a ha) P

/-- Actual compatible left quotient comparisons retain the original connecting-kernel reader. -/
@[reassoc]
theorem leftTorResolutionKernelIso_naturality (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h)) :
    resolutionHomologyMap ((ModuleCat.BalancedTensor.groupBifunctor R).obj M) P Q φ.hom 1 ≫
        (leftTorResolutionKernelIso R M b hb Q).hom =
      (leftTorResolutionKernelIso R M a ha P).hom ≫
        kernel.map _ _
          (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map (leftDifferential R r))
          (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map (leftDifferential R s))
          (by rw [← Functor.map_comp, ← (leftPresentation_square_iff R a b r s).2 h,
            Functor.map_comp]) := by
  haveI : Projective (leftRegular.{u, v} R) := by
    change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
      (rightRegular.{u, v} Rᵐᵒᵖ))
    infer_instance
  exact chosenProjectivePresentationKernelIso_naturality
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
    (leftSequence R a) (leftSequence R b) (leftSequence_shortExact R a ha)
    (leftSequence_shortExact R b hb) (leftPresentationMorphism R a b r s h) P Q φ.hom
    (by simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero)

/-- Actual higher left-variable tensor homology also vanishes for every chosen left resolution. -/
theorem isZero_leftTorResolution_succ_succ (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (n : ℕ) :
    IsZero (leftTorResolutionGroup R M a P (n + 2)) := by
  haveI : Projective (leftRegular.{u, v} R) := by
    change Projective ((leftOppositeEquivalence.{u, v} R).functor.obj
      (rightRegular.{u, v} Rᵐᵒᵖ))
    infer_instance
  exact isZero_resolutionHomology_projectivePresentation
    ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
    (leftSequence.{u, v} R a) (leftSequence_shortExact R a ha) P n

end Left

end ModuleCat.RegularElement
