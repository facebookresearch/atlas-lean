/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactTargetPostcomposition
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedCochainHomotopyNaturality

/-!
# Identity and composition for exact target change

The canonical comparison between right derivation of `F ⋙ G` and right
derivation of `F` followed by `G.mapDerivedCategory` respects the identity and
composition constraints of the derived-category functors induced by exact
coefficients. Both equations use the original cochain units, the ordinary
functor unitors and associator, and the induced derived-category constraints.

The source is Grothendieck abelian and `F` is additive. Target changes are
additive and preserve finite limits and colimits; all derived worlds are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC gC wC uD vD wD uE vE wE uB vB wB

namespace CategoryTheory.Functor

private theorem derivedComp_inverseFactors
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : E ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (J : CochainComplex D ℤ) :
    (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
      H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J)) ≫
        (mapDerivedCategoryCompIso G H).hom.app (DerivedCategory.Q.obj J) =
      (G ⋙ H).mapDerivedCategoryFactors.inv.app J := by
  have hi : (mapHomologicalComplexCompIso (Iso.refl (G ⋙ H)) (.up ℤ)).hom.app J =
      𝟙 _ := by
    ext n
    rfl
  rw [mapDerivedCategoryCompIso_hom_app_Q_obj]
  simp only [hi, Functor.map_id, Category.comp_id, Category.id_comp]
  calc
    (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
      H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J)) ≫
        (H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app J) ≫
          H.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
            (G ⋙ H).mapDerivedCategoryFactors.inv.app J) =
      (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
        H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J ≫
          G.mapDerivedCategoryFactors.hom.app J)) ≫
          (H.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
            (G ⋙ H).mapDerivedCategoryFactors.inv.app J) := by
              simp only [Functor.map_comp, Category.assoc]
    _ = (G ⋙ H).mapDerivedCategoryFactors.inv.app J := by
      simp only [Iso.inv_hom_id_app, Functor.map_id, Category.comp_id,
        ← Category.assoc, Category.id_comp]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{gC} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  (F : C ⥤ D) [F.Additive]

private theorem postcomposition_unit_app
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex C ℤ) :
    (F ⋙ G).rightDerivedFunctorCochainUnit.app K ≫
        (rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.rightDerivedFunctorCochainUnit.app K) := by
  have hi : (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K =
      𝟙 _ := by
    ext n
    rfl
  simpa only [hi, Functor.map_id, Category.id_comp] using
    rightDerivedCochainPostcomposition_unit_app F G K

/-- Exact target change by the identity agrees with the right derived map of
the ordinary right unitor, through the induced identity constraint. -/
theorem rightDerivedCochainPostcompositionIso_id :
    (rightDerivedCochainPostcompositionIso F (𝟭 D)).hom ≫
        whiskerLeft F.rightDerivedFunctorCochain (mapDerivedCategoryIdIso D).hom ≫
        (rightUnitor F.rightDerivedFunctorCochain).hom =
      ((rightUnitor F).hom).rightDerivedFunctorCochain := by
  simp only [rightDerivedCochainPostcompositionIso_hom]
  apply rightDerived_ext (F ⋙ 𝟭 D).rightDerivedFunctorCochain
    (F ⋙ 𝟭 D).rightDerivedFunctorCochainUnit (HomologicalComplex.quasiIso C (.up ℤ))
    F.rightDerivedFunctorCochain
  apply NatTrans.ext
  funext K
  let J := (F.mapHomologicalComplex (.up ℤ)).obj K
  have hfactor : (𝟭 D).mapDerivedCategoryFactors.inv.app J ≫
      (mapDerivedCategoryIdIso D).hom.app (DerivedCategory.Q.obj J) = 𝟙 _ := by
    have hi : (mapHomologicalComplexIdIso D (.up ℤ)).hom.app J = 𝟙 _ := by
      ext n
      rfl
    rw [mapDerivedCategoryIdIso_hom_app, hi]
    simp only [Functor.map_id, Category.comp_id, Iso.inv_hom_id_app]
  have hunitor : (F ⋙ 𝟭 D).rightDerivedFunctorCochainUnit.app K ≫
      (((rightUnitor F).hom).rightDerivedFunctorCochain).app (DerivedCategory.Q.obj K) =
        F.rightDerivedFunctorCochainUnit.app K := by
    have hi : (((rightUnitor F).hom).mapHomologicalComplex (.up ℤ)).app K = 𝟙 _ := by
      ext n
      rfl
    have h := NatTrans.congr_app (((rightUnitor F).hom).rightDerivedFunctorCochain_fac) K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
    simpa only [hi, Functor.map_id, Category.id_comp] using h
  change (F ⋙ 𝟭 D).rightDerivedFunctorCochainUnit.app K ≫
      ((rightDerivedCochainPostcomposition F (𝟭 D)).app (DerivedCategory.Q.obj K) ≫
        ((mapDerivedCategoryIdIso D).hom.app
          (F.rightDerivedFunctorCochain.obj (DerivedCategory.Q.obj K)) ≫ 𝟙 _)) = _
  rw [Category.comp_id]
  calc
    (F ⋙ 𝟭 D).rightDerivedFunctorCochainUnit.app K ≫
        ((rightDerivedCochainPostcomposition F (𝟭 D)).app (DerivedCategory.Q.obj K) ≫
          (mapDerivedCategoryIdIso D).hom.app
            (F.rightDerivedFunctorCochain.obj (DerivedCategory.Q.obj K))) =
      ((F ⋙ 𝟭 D).rightDerivedFunctorCochainUnit.app K ≫
        (rightDerivedCochainPostcomposition F (𝟭 D)).app (DerivedCategory.Q.obj K)) ≫
          (mapDerivedCategoryIdIso D).hom.app
            (F.rightDerivedFunctorCochain.obj (DerivedCategory.Q.obj K)) :=
      (Category.assoc _ _ _).symm
    _ = ((𝟭 D).mapDerivedCategoryFactors.inv.app J ≫
          (𝟭 D).mapDerivedCategory.map (F.rightDerivedFunctorCochainUnit.app K)) ≫
        (mapDerivedCategoryIdIso D).hom.app
          (F.rightDerivedFunctorCochain.obj (DerivedCategory.Q.obj K)) := by
      rw [postcomposition_unit_app F (𝟭 D) K]
    _ = (𝟭 D).mapDerivedCategoryFactors.inv.app J ≫
        ((mapDerivedCategoryIdIso D).hom.app (DerivedCategory.Q.obj J) ≫
          F.rightDerivedFunctorCochainUnit.app K) := by
      rw [Category.assoc, (mapDerivedCategoryIdIso D).hom.naturality
        (F.rightDerivedFunctorCochainUnit.app K)]
    _ = ((𝟭 D).mapDerivedCategoryFactors.inv.app J ≫
        (mapDerivedCategoryIdIso D).hom.app (DerivedCategory.Q.obj J)) ≫
          F.rightDerivedFunctorCochainUnit.app K := (Category.assoc _ _ _).symm
    _ = F.rightDerivedFunctorCochainUnit.app K := by rw [hfactor, Category.id_comp]
    _ = _ := hunitor.symm

/-- Two successive exact target changes agree with their composite, using the
ordinary associator and the induced derived-category composition constraint. -/
theorem rightDerivedCochainPostcompositionIso_comp
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : E ⥤ B) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    ((associator F G H).hom).rightDerivedFunctorCochain ≫
        (rightDerivedCochainPostcompositionIso F (G ⋙ H)).hom =
      (rightDerivedCochainPostcompositionIso (F ⋙ G) H).hom ≫
        whiskerRight (rightDerivedCochainPostcompositionIso F G).hom H.mapDerivedCategory ≫
        (associator F.rightDerivedFunctorCochain G.mapDerivedCategory H.mapDerivedCategory).hom ≫
        whiskerLeft F.rightDerivedFunctorCochain (mapDerivedCategoryCompIso G H).hom := by
  simp only [rightDerivedCochainPostcompositionIso_hom]
  apply rightDerived_ext ((F ⋙ G) ⋙ H).rightDerivedFunctorCochain
    ((F ⋙ G) ⋙ H).rightDerivedFunctorCochainUnit (HomologicalComplex.quasiIso C (.up ℤ))
    (F.rightDerivedFunctorCochain ⋙ (G ⋙ H).mapDerivedCategory)
  apply NatTrans.ext
  funext K
  let J := (F.mapHomologicalComplex (.up ℤ)).obj K
  let u := F.rightDerivedFunctorCochainUnit.app K
  let v := ((F ⋙ G) ⋙ H).rightDerivedFunctorCochainUnit.app K
  let a := ((associator F G H).hom).rightDerivedFunctorCochain.app (DerivedCategory.Q.obj K)
  let x := (rightDerivedCochainPostcomposition F (G ⋙ H)).app (DerivedCategory.Q.obj K)
  let y := (rightDerivedCochainPostcomposition (F ⋙ G) H).app (DerivedCategory.Q.obj K)
  let z := H.mapDerivedCategory.map
    ((rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj K))
  let c := (mapDerivedCategoryCompIso G H).hom.app
    (F.rightDerivedFunctorCochain.obj (DerivedCategory.Q.obj K))
  have hassociator : v ≫ a = (F ⋙ (G ⋙ H)).rightDerivedFunctorCochainUnit.app K := by
    have hi : (((associator F G H).hom).mapHomologicalComplex (.up ℤ)).app K = 𝟙 _ := by
      ext n
      rfl
    have h := NatTrans.congr_app (((associator F G H).hom).rightDerivedFunctorCochain_fac) K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
    simpa only [hi, Functor.map_id, Category.id_comp] using h
  have hleft : v ≫ (a ≫ x) =
      (G ⋙ H).mapDerivedCategoryFactors.inv.app J ≫ (G ⋙ H).mapDerivedCategory.map u := by
    rw [← Category.assoc, hassociator, postcomposition_unit_app F (G ⋙ H) K]
  have hright : v ≫ (y ≫ (z ≫ c)) =
      (G ⋙ H).mapDerivedCategoryFactors.inv.app J ≫ (G ⋙ H).mapDerivedCategory.map u := by
    calc
      v ≫ (y ≫ (z ≫ c)) = ((v ≫ y) ≫ z) ≫ c := by simp only [Category.assoc]
      _ = ((H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map ((F ⋙ G).rightDerivedFunctorCochainUnit.app K)) ≫ z) ≫ c := by
        rw [postcomposition_unit_app (F ⋙ G) H K]
      _ = (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map ((F ⋙ G).rightDerivedFunctorCochainUnit.app K ≫
            (rightDerivedCochainPostcomposition F G).app (DerivedCategory.Q.obj K))) ≫ c := by
        simp only [z, Functor.map_comp, Category.assoc]
      _ = (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J ≫
            G.mapDerivedCategory.map u)) ≫ c := by
        rw [postcomposition_unit_app F G K]
      _ = (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J)) ≫
            (H.mapDerivedCategory.map (G.mapDerivedCategory.map u) ≫ c) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = (H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J)) ≫
            ((mapDerivedCategoryCompIso G H).hom.app (DerivedCategory.Q.obj J) ≫
              (G ⋙ H).mapDerivedCategory.map u) := by
        rw [(mapDerivedCategoryCompIso G H).hom.naturality u]
      _ = ((H.mapDerivedCategoryFactors.inv.app ((G.mapHomologicalComplex (.up ℤ)).obj J) ≫
          H.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app J)) ≫
            (mapDerivedCategoryCompIso G H).hom.app (DerivedCategory.Q.obj J)) ≫
              (G ⋙ H).mapDerivedCategory.map u := (Category.assoc _ _ _).symm
      _ = (G ⋙ H).mapDerivedCategoryFactors.inv.app J ≫ (G ⋙ H).mapDerivedCategory.map u := by
        rw [derivedComp_inverseFactors G H J]
  change v ≫ (a ≫ x) = v ≫ (y ≫ (z ≫ (𝟙 _ ≫ c)))
  rw [Category.id_comp]
  exact hleft.trans hright.symm

end CategoryTheory.Functor
