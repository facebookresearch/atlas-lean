/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductSecondPageTarget
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyRowTarget
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeIntNatTarget

/-!
# The physical finite-column successor is the original ordinary E₂ target comparison

The constructed physical first-page and native successor comparison preserves
the signed and normalized horizontal-homology row. Exact target transport of
the supported integer-to-natural comparison, including degree zero, carries
this equation to the actual nonnegative row. The same stored CE cochain
comparison then identifies it with the original injective-resolution reader.

Thus the physical successor comparison is the published canonical ordinary
`RᵖF(HᑫA)` target comparison. All original `Q`, row degrees and injective
resolution data remain fixed. No target-injective preservation, expected
page isomorphism, higher full-map or unrestricted weak-convergence result
is supplied or inferred.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD uE vE

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive] [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "M" => F.op.mapBicomplexInt Q.bicomplex
local notation "MH" => (F ⋙ H).op.mapBicomplexInt Q.bicomplex
local notation "e" => ComplexShape.embeddingUpNat
local notation "χ" q => (Functor.mapHomologicalComplexCompIso (F := F) (G := H)
  (Iso.refl (F ⋙ H)) (.up ℕ)).app (Q.homologyInjectiveResolution q).cocomplex

/-- The actual nonnegative row cohomology comparison uses its native
preserved-homology isomorphism and the same original row cochain target map. -/
def secondFamilyNatRowHomologyTargetIso (q : ℤ) (p : ℕ) :
    H.obj ((Q.secondFamilyNatHomologyRow F q).homology p) ≅
      (Q.secondFamilyNatHomologyRow (F ⋙ H) q).homology p :=
  (((Q.secondFamilyNatHomologyRow F q).sc p).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℕ) p).mapIso
      (Q.secondFamilyNatRowTargetIso F H q)

/-- The target reader uses the same stored source injective-resolution
complex; only native target homology and actual map composition are applied. -/
def secondFamilyStoredIRHomologyTargetIso (q : ℤ) (p : ℕ) :
    H.obj (((F.mapHomologicalComplex (.up ℕ)).obj
      (Q.homologyInjectiveResolution q).cocomplex).homology p) ≅
        (((F ⋙ H).mapHomologicalComplex (.up ℕ)).obj
          (Q.homologyInjectiveResolution q).cocomplex).homology p :=
  ((((F.mapHomologicalComplex (.up ℕ)).obj
    (Q.homologyInjectiveResolution q).cocomplex).sc p).mapHomologyIso H).symm ≪≫
      (HomologicalComplex.homologyFunctor E (.up ℕ) p).mapIso (χ q)

/-- The actual row comparison preserves the original stored-resolution
cohomology reader by the proved same-row cochain square. -/
@[reassoc]
theorem secondFamilyNatRowHomologyTargetIso_injective (q : ℤ) (p : ℕ) :
    (Q.secondFamilyNatRowHomologyTargetIso F H q p).hom ≫
        homologyMap (Q.secondFamilyNatRowInjectiveIso (F ⋙ H) q).hom p =
      H.map (homologyMap (Q.secondFamilyNatRowInjectiveIso F q).hom p) ≫
        (Q.secondFamilyStoredIRHomologyTargetIso F H q p).hom := by
  have hn := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor D (.up ℕ) p).map (Q.secondFamilyNatRowInjectiveIso F q).hom) H
  simp only [secondFamilyNatRowHomologyTargetIso, secondFamilyStoredIRHomologyTargetIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← homologyMap_comp, Q.secondFamilyNatRowTargetIso_injective F H q, homologyMap_comp]
  simpa only [HomologicalComplex.homologyMap, Category.assoc] using
    congrArg (fun f => f ≫ homologyMap (χ q).hom p) hn.symm

/-- The same actual row target comparison commutes with supported
integer-to-natural cohomology, including the original boundary at zero. -/
@[reassoc]
theorem secondFamilyHorizontalHomologyTargetIso_nonnegative (q : ℤ) (p : ℕ) :
    (horizontalRowHomologyTargetIso M H q (p : ℤ)).hom ≫
        ((MH.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom =
      H.map ((M.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom ≫
        (Q.secondFamilyNatRowHomologyTargetIso F H q p).hom := by
  let R := M.dualResolutionHorizontalHomologyComplex q
  let λ := (mapUnopHorizontalHomologyIso M H q).hom
  letI : ((H.mapHomologicalComplex (.up ℤ)).obj R).IsStrictlySupported e :=
    isStrictlySupported_embeddingUpNat_of_negative_zero _
      (fun i hi => H.map_isZero (Q.secondFamilyHomologyRow_isZero_neg F i q hi))
  have hn := nonnegativeIntNatHomologyIso_naturality λ p
  have ht := map_nonnegativeIntNatHomologyIso_hom R H
    (fun i hi => Q.secondFamilyHomologyRow_isZero_neg F i q hi) p
  simp only [horizontalRowHomologyTargetIso, secondFamilyNatRowHomologyTargetIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [hn, ← reassoc_of% ht]
  simp only [secondFamilyNatRowTargetIso, Iso.trans_hom, Functor.mapIso_hom,
    homologyMap_comp, Category.assoc]

variable (b : ℤ) (hupper : ∀ i r : ℤ, b ≤ r → IsZero ((M.X i).X r))

local instance secondFamilyPhysicalTarget_hasTotal : MH.HasTotal (.down ℤ) := by
  change (H.op.mapBicomplexInt M).HasTotal (.down ℤ)
  exact hasTotal_map_of_finiteColumns M H (Q.secondFamilyMappedNegativeSupport F) b hupper

variable [HasInjectiveResolutions C]

/-- The original finite-column physical successor comparison preserves
the same stored CE resolution reader, before the ordinary derived endpoint. -/
@[reassoc]
theorem secondFamilyPhysicalTargetIso_stored (p : ℕ) (q : ℤ) :
    (finiteColumnSecondPageTargetIso M H (Q.secondFamilyMappedNegativeSupport F)
      b hupper ((p : ℤ), q)).hom ≫
        (Q.secondFamilyPageTwoStoredResolutionIso (F ⋙ H) p q).hom =
      H.map (Q.secondFamilyPageTwoStoredResolutionIso F p q).hom ≫
        (Q.secondFamilyStoredIRHomologyTargetIso F H q p).hom := by
  simp only [secondFamilyPageTwoStoredResolutionIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [finiteColumnSecondPageTargetIso_homologyRow_assoc M H
      (Q.secondFamilyMappedNegativeSupport F) b hupper (p : ℤ) q,
    Q.secondFamilyHorizontalHomologyTargetIso_nonnegative_assoc F H q p,
    Q.secondFamilyNatRowHomologyTargetIso_injective F H q p]

/-- The physical first-page/successor construction is the actual
published target comparison computed through the same stored source resolution. -/
theorem secondFamilyPhysicalTargetIso_eq_stored (p : ℕ) (q : ℤ) :
    finiteColumnSecondPageTargetIso M H (Q.secondFamilyMappedNegativeSupport F)
        b hupper ((p : ℤ), q) = Q.secondFamilyPageTwoStoredTargetIso F H b hupper p q := by
  apply Iso.ext
  apply (cancel_mono (Q.secondFamilyPageTwoStoredResolutionIso (F ⋙ H) p q).hom).1
  rw [Q.secondFamilyPhysicalTargetIso_stored F H b hupper p q]
  simp only [secondFamilyStoredIRHomologyTargetIso, secondFamilyPageTwoStoredTargetIso,
    HomologicalComplex.mapHomologyFunctorIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual physical native successor map satisfies the original
ordinary `RᵖF(HᑫA)` target square with the canonical inverse RD comparison. -/
@[reassoc]
theorem secondFamilyPhysicalTargetIso_comparison (p : ℕ) (q : ℤ) :
    (finiteColumnSecondPageTargetIso M H (Q.secondFamilyMappedNegativeSupport F)
      b hupper ((p : ℤ), q)).hom ≫ (Q.secondFamilyPageTwoDerivedIso (F ⋙ H) p q).hom =
      H.map (Q.secondFamilyPageTwoDerivedIso F p q).hom ≫
        (F.rightDerivedCompIso H p).inv.app (A.homology q) := by
  rw [Q.secondFamilyPhysicalTargetIso_eq_stored F H b hupper p q]
  exact Q.secondFamilyPageTwoStoredTargetIso_comparison F H b hupper p q

/-- In degree zero the same physical successor comparison preserves
the original CE stored-resolution unit before any output reader is chosen. -/
theorem secondFamilyStoredNativeUnit_physicalTarget (q : ℤ) :
    H.map (Q.secondFamilyStoredNativeUnit F q) ≫
        (finiteColumnSecondPageTargetIso M H (Q.secondFamilyMappedNegativeSupport F)
          b hupper (0, q)).hom = Q.secondFamilyStoredNativeUnit (F ⋙ H) q := by
  rw [Q.secondFamilyPhysicalTargetIso_eq_stored F H b hupper 0 q]
  exact Q.secondFamilyStoredNativeUnit_target F H b hupper q

end CochainComplex.InjectiveCartanEilenbergResolutionInt
