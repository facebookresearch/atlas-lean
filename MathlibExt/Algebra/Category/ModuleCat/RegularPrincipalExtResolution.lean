/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCohomologyNaturality
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalProjectiveDimension

/-!
# Principal Ext read through arbitrary supplied projective resolutions

The native Hom-complex cohomology of any supplied resolution has the
existing scalar-action cokernel reader. Its original class is the native
resolution image of the positive intrinsic Yoneda class. Actual compatible
resolution maps and coefficient maps preserve this reader, with right
coefficient `m*r` and left coefficient `r*m` in the contravariant direction.

All higher Hom-complex classes vanish for every resolution. Neither the
resolution nor a comparison isomorphism is a factory or a conclusion
assumed by this interface. The original module/ring heights are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex.HomComplex

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The existing native Hom-complex classes of a supplied principal right resolution. -/
abbrev rightExtResolutionGroup (a : R) (P : ProjectiveResolution (quotient.{u, v} R a))
    (n : ℕ) : AddCommGrpCat.{max u v} :=
  AddCommGrpCat.of (CohomologyClass P.cochainComplex
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).obj M) n)

/-- The native Ext equivalence gives the original principal cokernel reader in the chosen model. -/
def rightExtResolutionOneIso (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) :
    rightExtResolutionGroup R M a P 1 ≅ coefficientRightCokernel R a M :=
  (P.extAddEquivCohomologyClass (Y := M) (n := 1)).symm.toAddCommGrpIso ≪≫
    quotientExtOneIso.{u, v} R M a ha

/-- The original positive Yoneda class in the native cohomology of any supplied resolution. -/
def rightExtResolutionClass (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m : M) :
    rightExtResolutionGroup R M a P 1 :=
  P.extEquivCohomologyClass (quotientExtOneClass.{u, v} R M a ha m)

/-- Every chosen-resolution original class reads as the same additive coefficient representative. -/
theorem rightExtResolutionClass_read (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m : M) :
    (rightExtResolutionOneIso R M a ha P).hom (rightExtResolutionClass R M a ha P m) =
      cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M)) m := by
  change (quotientExtOneIso.{u, v} R M a ha).hom
    (P.extEquivCohomologyClass.symm
      (P.extEquivCohomologyClass (quotientExtOneClass.{u, v} R M a ha m))) = _
  rw [Equiv.symm_apply_apply, quotientExtOneIso_class]

/-- Actual cochain precomposition by a native compatible resolution map. -/
def rightExtResolutionMap {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b)) {f : quotient.{u, v} R a ⟶ quotient.{u, v} R b}
    (φ : ProjectiveResolution.Hom P Q f) :
    rightExtResolutionGroup R M b Q 1 ⟶ rightExtResolutionGroup R M a P 1 :=
  AddCommGrpCat.ofHom (CohomologyClass.precompMap φ.hom')

/-- The actual lifted principal presentation map uses the original right coefficient `m*r`. -/
theorem rightExtResolutionMap_class (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h.symm)) (m : M) :
    rightExtResolutionMap R M P Q φ (rightExtResolutionClass R M b hb Q m) =
      rightExtResolutionClass R M a ha P (coefficientRightAction R r M m) := by
  change CohomologyClass.precompMap φ.hom'
    (Q.extEquivCohomologyClass (quotientExtOneClass R M b hb m)) = _
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ]
  change P.extEquivCohomologyClass
    (quotientExtOnePullback R M a b r s h (quotientExtOneClass R M b hb m)) = _
  rw [quotientExtOnePullback_class R M a b r s h ha hb m]

/-- The actual lifted-complex comparison is normalized by the existing scalar cokernel readers. -/
@[reassoc]
theorem rightExtResolutionOneIso_naturality (a b r s : R) (h : b * r = s * a)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (principalQuotientMap R a b r s h.symm)) :
    rightExtResolutionMap R M P Q φ ≫ (rightExtResolutionOneIso R M a ha P).hom =
      (rightExtResolutionOneIso R M b hb Q).hom ≫
        coefficientRightPresentationMap R M a b r s h := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  change (quotientExtOneIso R M a ha).hom
      (P.extEquivCohomologyClass.symm (CohomologyClass.precompMap φ.hom'
        (Q.extEquivCohomologyClass e))) =
    coefficientRightPresentationMap R M a b r s h
      ((quotientExtOneIso R M b hb).hom e)
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ, Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (quotientExtOnePullback_cokernel R M a b r s h ha hb) e

/-- Different compatible lifts induce the same actual principal Ext-model map. -/
theorem rightExtResolutionMap_eq_of_same_lift {a b : R}
    (P : ProjectiveResolution (quotient.{u, v} R a))
    (Q : ProjectiveResolution (quotient.{u, v} R b)) {f : quotient.{u, v} R a ⟶ quotient.{u, v} R b}
    (φ ψ : ProjectiveResolution.Hom P Q f) :
    rightExtResolutionMap R M P Q φ = rightExtResolutionMap R M P Q ψ :=
  congrArg AddCommGrpCat.ofHom (ProjectiveResolution.cohomologyPrecomp_eq_of_same_lift φ ψ)

/-- Every native identity lift carries the original class between the two supplied Ext models. -/
theorem rightExtResolutionMap_identity_class (a : R) (ha : IsLeftRegular a)
    (P Q : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P Q (𝟙 _)) (m : M) :
    rightExtResolutionMap R M P Q φ (rightExtResolutionClass R M a ha Q m) =
      rightExtResolutionClass R M a ha P m := by
  change CohomologyClass.precompMap φ.hom'
    (Q.extEquivCohomologyClass (quotientExtOneClass R M a ha m)) = _
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ, Ext.mk₀_id_comp]

/-- Zero has the zero actual Ext class in every native principal resolution model. -/
@[simp]
theorem rightExtResolutionClass_zero (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) :
    rightExtResolutionClass R M a ha P 0 = 0 := by
  rw [rightExtResolutionClass, quotientExtOneClass_zero]
  exact P.extEquivCohomologyClass_zero _ _

/-- Actual postcomposition in the native Hom complex of the supplied resolution. -/
def rightExtResolutionCoefficientMap (a : R) (P : ProjectiveResolution (quotient.{u, v} R a))
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionGroup R M a P 1 ⟶ rightExtResolutionGroup R M' a P 1 :=
  AddCommGrpCat.ofHom (CohomologyClass.postcompMap
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g))

/-- Native Hom-complex coefficient maps retain the same original principal coefficient. -/
theorem rightExtResolutionCoefficientMap_class (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (m : M)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionCoefficientMap R M a P g (rightExtResolutionClass R M a ha P m) =
      rightExtResolutionClass R M' a ha P (g.hom m) := by
  change CohomologyClass.postcompMap
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g)
    (P.extEquivCohomologyClass (quotientExtOneClass R M a ha m)) = _
  rw [ProjectiveResolution.extEquivCohomologyClass_postcomp]
  change P.extEquivCohomologyClass
    (quotientExtOneCoefficientMap R M a g (quotientExtOneClass R M a ha m)) = _
  rw [quotientExtOneClass_coefficient]

/-- The actual coefficient map is normalized by the original scalar-action cokernel reader. -/
@[reassoc]
theorem rightExtResolutionOneIso_coefficient (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a))
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    rightExtResolutionCoefficientMap R M a P g ≫ (rightExtResolutionOneIso R M' a ha P).hom =
      (rightExtResolutionOneIso R M a ha P).hom ≫ coefficientRightCokernelMap R a g := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := P.extEquivCohomologyClass.surjective x
  change (quotientExtOneIso R M' a ha).hom
      (P.extEquivCohomologyClass.symm (CohomologyClass.postcompMap
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} Rᵐᵒᵖ) 0).map g)
          (P.extEquivCohomologyClass e))) =
    coefficientRightCokernelMap R a g ((quotientExtOneIso R M a ha).hom e)
  rw [ProjectiveResolution.extEquivCohomologyClass_postcomp, Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (quotientExtOneIso_coefficient R M a ha g) e

/-- Higher native Hom-complex classes vanish for every supplied principal right resolution. -/
theorem rightExtResolution_succ_succ_eq_zero (a : R) (ha : IsLeftRegular a)
    (P : ProjectiveResolution (quotient.{u, v} R a)) (n : ℕ)
    (x : rightExtResolutionGroup R M a P (n + 2)) : x = 0 := by
  letI := quotient_hasProjectiveDimensionLE_one.{u, v} R a ha
  exact ProjectiveResolution.cohomologyClass_eq_zero_of_projectiveDimension P 2 (by omega) x

section Left

variable (N : ModuleCat.{max u v} R)

/-- The native Hom-complex cohomology of any supplied principal left resolution. -/
abbrev leftExtResolutionGroup (a : R) (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (n : ℕ) : AddCommGrpCat.{max u v} :=
  AddCommGrpCat.of (CohomologyClass P.cochainComplex
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).obj N) n)

/-- The native chosen-resolution Ext equivalence gives the actual left scalar-cokernel reader. -/
def leftExtResolutionOneIso (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) :
    leftExtResolutionGroup R N a P 1 ≅ coefficientLeftCokernel R N a :=
  (P.extAddEquivCohomologyClass (Y := N) (n := 1)).symm.toAddCommGrpIso ≪≫
    leftQuotientExtOneIso.{u, v} R N a ha

/-- The positive original left connecting class in any supplied native resolution. -/
def leftExtResolutionClass (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (n : N) :
    leftExtResolutionGroup R N a P 1 :=
  P.extEquivCohomologyClass (leftQuotientExtOneClass R N a ha n)

/-- The chosen-resolution left class retains its original positive coefficient reader. -/
theorem leftExtResolutionClass_read (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (n : N) :
    (leftExtResolutionOneIso R N a ha P).hom (leftExtResolutionClass R N a ha P n) =
      cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a N)) n := by
  change (leftQuotientExtOneIso R N a ha).hom
    (P.extEquivCohomologyClass.symm
      (P.extEquivCohomologyClass (leftQuotientExtOneClass R N a ha n))) = _
  rw [Equiv.symm_apply_apply, leftQuotientExtOneIso_class]

/-- The actual contravariant cochain map between supplied principal left resolutions. -/
def leftExtResolutionMap {a b : R}
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    {f : leftQuotient.{u, v} R a ⟶ leftQuotient.{u, v} R b}
    (φ : ProjectiveResolution.Hom P Q f) :
    leftExtResolutionGroup R N b Q 1 ⟶ leftExtResolutionGroup R N a P 1 :=
  AddCommGrpCat.ofHom (CohomologyClass.precompMap φ.hom')

/-- The actual left lift retains the positive first-component coefficient `r*n`. -/
theorem leftExtResolutionMap_class (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h)) (n : N) :
    leftExtResolutionMap R N P Q φ (leftExtResolutionClass R N b hb Q n) =
      leftExtResolutionClass R N a ha P (r • n) := by
  change CohomologyClass.precompMap φ.hom'
    (Q.extEquivCohomologyClass (leftQuotientExtOneClass R N b hb n)) = _
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ]
  change P.extEquivCohomologyClass
    (leftQuotientExtOnePullback R N a b r s h (leftQuotientExtOneClass R N b hb n)) = _
  rw [leftQuotientExtOnePullback_class R N a b r s h ha hb n]

/-- Every actual left comparison uses the same original positive left scalar cokernel reader. -/
@[reassoc]
theorem leftExtResolutionOneIso_naturality (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (Q : ProjectiveResolution (leftQuotient.{u, v} R b))
    (φ : ProjectiveResolution.Hom P Q (leftQuotientMap R a b r s h)) :
    leftExtResolutionMap R N P Q φ ≫ (leftExtResolutionOneIso R N a ha P).hom =
      (leftExtResolutionOneIso R N b hb Q).hom ≫ coefficientLeftPresentationMap R N a b r s h := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := Q.extEquivCohomologyClass.surjective x
  change (leftQuotientExtOneIso R N a ha).hom
      (P.extEquivCohomologyClass.symm (CohomologyClass.precompMap φ.hom'
        (Q.extEquivCohomologyClass e))) =
    coefficientLeftPresentationMap R N a b r s h ((leftQuotientExtOneIso R N b hb).hom e)
  rw [ProjectiveResolution.extEquivCohomologyClass_precomp φ, Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (leftQuotientExtOnePullback_cokernel R N a b r s h ha hb) e

/-- Native Hom-complex coefficient postcomposition for the supplied left resolution. -/
def leftExtResolutionCoefficientMap (a : R)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    leftExtResolutionGroup R N a P 1 ⟶ leftExtResolutionGroup R N' a P 1 :=
  AddCommGrpCat.ofHom (CohomologyClass.postcompMap
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).map g))

/-- Actual left coefficient maps retain the original positive coefficient in every resolution. -/
theorem leftExtResolutionCoefficientMap_class (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (n : N)
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    leftExtResolutionCoefficientMap R N a P g (leftExtResolutionClass R N a ha P n) =
      leftExtResolutionClass R N' a ha P (g.hom n) := by
  change CohomologyClass.postcompMap
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).map g)
    (P.extEquivCohomologyClass (leftQuotientExtOneClass R N a ha n)) = _
  rw [ProjectiveResolution.extEquivCohomologyClass_postcomp]
  change P.extEquivCohomologyClass
    (leftQuotientExtOneCoefficientMap R N a g (leftQuotientExtOneClass R N a ha n)) = _
  rw [leftQuotientExtOneClass_coefficient]

/-- The actual left model coefficient map retains the original scalar-action cokernel reader. -/
@[reassoc]
theorem leftExtResolutionOneIso_coefficient (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    {N' : ModuleCat.{max u v} R} (g : N ⟶ N') :
    leftExtResolutionCoefficientMap R N a P g ≫ (leftExtResolutionOneIso R N' a ha P).hom =
      (leftExtResolutionOneIso R N a ha P).hom ≫ coefficientLeftCokernelMap R N a g := by
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨e, rfl⟩ := P.extEquivCohomologyClass.surjective x
  change (leftQuotientExtOneIso R N' a ha).hom
      (P.extEquivCohomologyClass.symm (CohomologyClass.postcompMap
        ((CochainComplex.singleFunctor (ModuleCat.{max u v} R) 0).map g)
          (P.extEquivCohomologyClass e))) =
    coefficientLeftCokernelMap R N a g ((leftQuotientExtOneIso R N a ha).hom e)
  rw [ProjectiveResolution.extEquivCohomologyClass_postcomp, Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (leftQuotientExtOneIso_coefficient R N a ha g) e

/-- Higher native Hom-complex classes vanish for every supplied principal left resolution. -/
theorem leftExtResolution_succ_succ_eq_zero (a : R) (ha : IsRightRegular a)
    (P : ProjectiveResolution (leftQuotient.{u, v} R a)) (n : ℕ)
    (x : leftExtResolutionGroup R N a P (n + 2)) : x = 0 := by
  letI := leftQuotient_hasProjectiveDimensionLE_one.{u, v} R a ha
  exact ProjectiveResolution.cohomologyClass_eq_zero_of_projectiveDimension P 2 (by omega) x

end Left

end ModuleCat.RegularElement
