/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtResolution
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalTorResolution
public import MathlibExt.Algebra.Category.ModuleCat.PrincipalTorRingMapComposition

/-!
# Actual scalar comparisons in arbitrary principal resolution models

Native Ext restriction/pullback and the existing balanced `mapAlong` Tor
comparison may be read through any two supplied projective resolutions.
Their actual class maps and coefficient readers remain unchanged.
The construction uses native resolution equivalences and already proved
intrinsic comparisons, not expected isomorphisms or projectivity of a
restricted projective resolution. Ring and coefficient heights remain
independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe uR uS v

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] (f : R →+* S)

section Ext

variable (M : ModuleCat.{max uR uS v} Sᵐᵒᵖ) (a : R)
  (P : ProjectiveResolution (quotient.{uR, max uR uS v} R a))
  (Q : ProjectiveResolution (quotient.{uS, max uR uS v} S (f a)))

/-- The actual intrinsic native Ext ring map in any two supplied native cohomology models. -/
def rightExtResolutionChangeOfRings :
    rightExtResolutionGroup S M (f a) Q 1 ⟶
      rightExtResolutionGroup R (restrictedRightCoefficient f M) a P 1 :=
  Q.extAddEquivCohomologyClass.symm.toAddCommGrpIso.hom ≫
    quotientExtOneChangeOfRings f M a ≫ P.extAddEquivCohomologyClass.toAddCommGrpIso.hom

/-- Arbitrary-model Ext ring maps retain the same original positive coefficient class. -/
theorem rightExtResolutionChangeOfRings_class (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) (m : M) :
    rightExtResolutionChangeOfRings f M a P Q
        (rightExtResolutionClass S M (f a) hfa Q m) =
      rightExtResolutionClass R (restrictedRightCoefficient f M) a ha P m := by
  change P.extEquivCohomologyClass (quotientExtOneChangeOfRings f M a
    (Q.extEquivCohomologyClass.symm
      (Q.extEquivCohomologyClass (quotientExtOneClass S M (f a) hfa m)))) = _
  rw [Equiv.symm_apply_apply, quotientExtOneChangeOfRings_class f M a ha hfa m]

/-- The native Ext ring comparison has the unchanged scalar-cokernel reader in every model. -/
@[reassoc]
theorem rightExtResolutionChangeOfRings_read (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    rightExtResolutionChangeOfRings f M a P Q ≫
        (rightExtResolutionOneIso R (restrictedRightCoefficient f M) a ha P).hom =
      (rightExtResolutionOneIso S M (f a) hfa Q).hom ≫
        (coefficientRightCokernelRestrictionIso f M a).hom := by
  simp only [rightExtResolutionChangeOfRings, rightExtResolutionOneIso, Iso.trans_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [quotientExtOneChangeOfRings_cokernel f M a ha hfa]

/-- The native principal Ext ring map earns an isomorphism in every chosen-resolution model. -/
theorem rightExtResolutionChangeOfRings_isIso (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) : IsIso (rightExtResolutionChangeOfRings f M a P Q) := by
  haveI := quotientExtOneChangeOfRings_isIso f M a ha hfa
  dsimp only [rightExtResolutionChangeOfRings]
  infer_instance

/-- Compatible identity lifts in either supplied resolution preserve the native ring map. -/
theorem rightExtResolutionChangeOfRings_choice
    (P' : ProjectiveResolution (quotient.{uR, max uR uS v} R a))
    (Q' : ProjectiveResolution (quotient.{uS, max uR uS v} S (f a)))
    (φ : ProjectiveResolution.Hom P P' (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q Q' (𝟙 _)) :
    rightExtResolutionMap S M Q Q' ψ ≫ rightExtResolutionChangeOfRings f M a P Q =
      rightExtResolutionChangeOfRings f M a P' Q' ≫
        rightExtResolutionMap R (restrictedRightCoefficient f M) P P' φ := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q'.extEquivCohomologyClass.surjective x
  change P.extEquivCohomologyClass (quotientExtOneChangeOfRings f M a
      (Q.extEquivCohomologyClass.symm (CohomologyClass.precompMap ψ.hom'
        (Q'.extEquivCohomologyClass e)))) =
    CohomologyClass.precompMap φ.hom'
      (P'.extEquivCohomologyClass (quotientExtOneChangeOfRings f M a
        (Q'.extEquivCohomologyClass.symm (Q'.extEquivCohomologyClass e))))
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp ψ,
    ProjectiveResolution.extEquivCohomologyClass_precomp φ]
  simp only [Equiv.symm_apply_apply, Ext.mk₀_id_comp]

/-- Actual model coefficient maps commute with the intrinsic native ring comparison. -/
theorem rightExtResolutionChangeOfRings_coefficient (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) {M' : ModuleCat.{max uR uS v} Sᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionCoefficientMap S M (f a) Q g ≫
        rightExtResolutionChangeOfRings f M' a P Q =
      rightExtResolutionChangeOfRings f M a P Q ≫
        rightExtResolutionCoefficientMap R (restrictedRightCoefficient f M) a P
          ((ModuleCat.restrictScalars f.op).map g) := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  change P.extEquivCohomologyClass (quotientExtOneChangeOfRings f M' a
      (Q.extEquivCohomologyClass.symm (CohomologyClass.postcompMap
        ((CochainComplex.singleFunctor (ModuleCat.{max uR uS v} Sᵐᵒᵖ) 0).map g)
          (Q.extEquivCohomologyClass e)))) =
    CohomologyClass.postcompMap
      ((CochainComplex.singleFunctor (ModuleCat.{max uR uS v} Rᵐᵒᵖ) 0).map
        ((ModuleCat.restrictScalars f.op).map g))
      (P.extEquivCohomologyClass (quotientExtOneChangeOfRings f M a
        (Q.extEquivCohomologyClass.symm (Q.extEquivCohomologyClass e))))
  simp only [ProjectiveResolution.extEquivCohomologyClass_postcomp, Equiv.symm_apply_apply]
  exact congrArg P.extEquivCohomologyClass
    (ConcreteCategory.congr_hom (quotientExtOneChangeOfRings_coefficient f M a ha hfa g) e)

end Ext

section LeftExt

variable (M : ModuleCat.{max uR uS v} S) (a : R)
  (P : ProjectiveResolution (leftQuotient.{uR, max uR uS v} R a))
  (Q : ProjectiveResolution (leftQuotient.{uS, max uR uS v} S (f a)))

/-- The actual native left Ext restriction map in arbitrary supplied cohomology models. -/
def leftExtResolutionChangeOfRings :
    leftExtResolutionGroup S M (f a) Q 1 ⟶
      leftExtResolutionGroup R ((ModuleCat.restrictScalars f).obj M) a P 1 :=
  Q.extAddEquivCohomologyClass.symm.toAddCommGrpIso.hom ≫
    leftQuotientExtOneChangeOfRings f M a ≫ P.extAddEquivCohomologyClass.toAddCommGrpIso.hom

/-- Native arbitrary-model left Ext ring maps retain the original positive coefficient. -/
theorem leftExtResolutionChangeOfRings_class (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) (m : M) :
    leftExtResolutionChangeOfRings f M a P Q (leftExtResolutionClass S M (f a) hfa Q m) =
      leftExtResolutionClass R ((ModuleCat.restrictScalars f).obj M) a ha P m := by
  change P.extEquivCohomologyClass (leftQuotientExtOneChangeOfRings f M a
    (Q.extEquivCohomologyClass.symm
      (Q.extEquivCohomologyClass (leftQuotientExtOneClass S M (f a) hfa m)))) = _
  rw [Equiv.symm_apply_apply, leftQuotientExtOneChangeOfRings_class f M a ha hfa m]

/-- The native left ring map has the same original scalar-action reader in every supplied model. -/
@[reassoc]
theorem leftExtResolutionChangeOfRings_read (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) :
    leftExtResolutionChangeOfRings f M a P Q ≫
        (leftExtResolutionOneIso R ((ModuleCat.restrictScalars f).obj M) a ha P).hom =
      (leftExtResolutionOneIso S M (f a) hfa Q).hom ≫
        (coefficientLeftCokernelRestrictionIso f M a).hom := by
  simp only [leftExtResolutionChangeOfRings, leftExtResolutionOneIso, Iso.trans_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [leftQuotientExtOneChangeOfRings_cokernel f M a ha hfa]

/-- The actual principal left comparison is an earned isomorphism in arbitrary resolution models. -/
theorem leftExtResolutionChangeOfRings_isIso (ha : IsRightRegular a)
    (hfa : IsRightRegular (f a)) : IsIso (leftExtResolutionChangeOfRings f M a P Q) := by
  haveI := leftQuotientExtOneChangeOfRings_isIso f M a ha hfa
  dsimp only [leftExtResolutionChangeOfRings]
  infer_instance

/-- Actual left resolution changes preserve the same native intrinsic ring comparison. -/
theorem leftExtResolutionChangeOfRings_choice
    (P' : ProjectiveResolution (leftQuotient.{uR, max uR uS v} R a))
    (Q' : ProjectiveResolution (leftQuotient.{uS, max uR uS v} S (f a)))
    (φ : ProjectiveResolution.Hom P P' (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q Q' (𝟙 _)) :
    leftExtResolutionMap S M Q Q' ψ ≫ leftExtResolutionChangeOfRings f M a P Q =
      leftExtResolutionChangeOfRings f M a P' Q' ≫
        leftExtResolutionMap R ((ModuleCat.restrictScalars f).obj M) P P' φ := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q'.extEquivCohomologyClass.surjective x
  change P.extEquivCohomologyClass (leftQuotientExtOneChangeOfRings f M a
      (Q.extEquivCohomologyClass.symm (CohomologyClass.precompMap ψ.hom'
        (Q'.extEquivCohomologyClass e)))) =
    CohomologyClass.precompMap φ.hom'
      (P'.extEquivCohomologyClass (leftQuotientExtOneChangeOfRings f M a
        (Q'.extEquivCohomologyClass.symm (Q'.extEquivCohomologyClass e))))
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp ψ,
    ProjectiveResolution.extEquivCohomologyClass_precomp φ]
  simp only [Equiv.symm_apply_apply, Ext.mk₀_id_comp]

end LeftExt

section Tor

variable (N : ModuleCat.{max uR uS v} S) (a : R)
  (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a))
  (P : ProjectiveResolution (quotient.{uR, max uR uS v} R a))
  (Q : ProjectiveResolution (quotient.{uS, max uR uS v} S (f a)))

/-- The existing actual balanced ring comparison read through supplied native resolutions. -/
def rightTorResolutionChangeOfRings :
    rightTorResolutionGroup R (ringMapRestrictedCoefficient f N) a P 1 ⟶
      rightTorResolutionGroup S N (f a) Q 1 :=
  (P.isoLeftDerivedObj (rightTensorGroup R (ringMapRestrictedCoefficient f N)) 1).inv ≫
    principalRightTorChangeOfRings f N a ha hfa ≫
      (Q.isoLeftDerivedObj (rightTensorGroup S N) 1).hom

/-- Every native-model balanced ring comparison has the original unchanged annihilator reader. -/
@[reassoc]
theorem rightTorResolutionChangeOfRings_read :
    rightTorResolutionChangeOfRings f N a ha hfa P Q ≫
        (rightTorResolutionOneIso S N (f a) hfa Q).hom =
      (rightTorResolutionOneIso R (ringMapRestrictedCoefficient f N) a ha P).hom ≫
        (principalAnnihilatorRingIso f N a).hom := by
  simp only [rightTorResolutionChangeOfRings, rightTorResolutionOneIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [principalRightTorChangeOfRings_annihilator f N a ha hfa]

/-- The actual balanced comparison remains an earned isomorphism in every native model. -/
instance rightTorResolutionChangeOfRings_isIso :
    IsIso (rightTorResolutionChangeOfRings f N a ha hfa P Q) := by
  dsimp only [rightTorResolutionChangeOfRings]
  infer_instance

/-- Actual identity comparison maps on either supplied tensor resolution preserve the ring map. -/
theorem rightTorResolutionChangeOfRings_choice
    (P' : ProjectiveResolution (quotient.{uR, max uR uS v} R a))
    (Q' : ProjectiveResolution (quotient.{uS, max uR uS v} S (f a)))
    (φ : ProjectiveResolution.Hom P P' (𝟙 _))
    (ψ : ProjectiveResolution.Hom Q Q' (𝟙 _)) :
    rightTorResolutionMap R (ringMapRestrictedCoefficient f N) P P' φ ≫
        rightTorResolutionChangeOfRings f N a ha hfa P' Q' =
      rightTorResolutionChangeOfRings f N a ha hfa P Q ≫ rightTorResolutionMap S N Q Q' ψ := by
  have hP := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 _) P P' φ.hom
    (by simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero)
    (rightTensorGroup R (ringMapRestrictedCoefficient f N)) 1
  have hQ := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 _) Q Q' ψ.hom
    (by simpa only [ChainComplex.single₀_map_f_zero] using ψ.hom_f_zero_comp_π_f_zero)
    (rightTensorGroup S N) 1
  simp only [Functor.map_id, Category.comp_id] at hP hQ
  apply (cancel_mono (Q'.isoLeftDerivedObj (rightTensorGroup S N) 1).inv).1
  simp only [rightTorResolutionChangeOfRings, rightTorResolutionMap, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hP.symm]
  simp only [Category.assoc, hQ.symm, Iso.hom_inv_id_assoc]

end Tor

end ModuleCat.RegularElement
