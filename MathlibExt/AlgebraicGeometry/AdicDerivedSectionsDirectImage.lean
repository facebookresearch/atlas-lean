/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedContracts
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Derived sections of a pro-étale direct image -/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AdicDerivedContracts ProEtaleCohomologyFunctoriality

attribute [local instance] HasDerivedCategory.standard
variable (R : Type) [CommRing R]

private noncomputable def cochainComparison {Y X : Scheme} (f : Y ⟶ X) :
    (pushforward R f).mapCochainComplexPlus ⋙ (sections R X).mapCochainComplexPlus ≅
      (sections R Y).mapCochainComplexPlus :=
  NatIso.ofComponents (cochainSectionsPushforward R f) (by
    intro K L u
    apply (CochainComplex.Plus.ι (ModuleCat.{1} R)).map_injective
    exact ((Functor.mapHomologicalComplexCompIso (sectionsPushforward R f)
      (.up ℤ)).hom.naturality u.hom))

private theorem reverse_unit_fac {C : Type*} [Category C] {A B D E : C}
    (e : A ≅ B) (δ : D ≅ E) (a : B ⟶ D) (b : A ⟶ E)
    (h : a ≫ δ.hom = e.inv ≫ b) : b ≫ δ.inv = e.hom ≫ a := by
  calc
    b ≫ δ.inv = e.hom ≫ (e.inv ≫ b) ≫ δ.inv := by simp
    _ = e.hom ≫ (a ≫ δ.hom) ≫ δ.inv := by rw [h]
    _ = e.hom ≫ a := by simp

private def onInj {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) [F.PreservesInjectiveObjects] : InjectiveObject A ⥤ InjectiveObject B where
  obj J := ⟨F.obj J.obj, F.injective_obj_of_injective J.property⟩
  map u := ObjectProperty.homMk (F.map u.hom)
  map_id J := by apply ObjectProperty.hom_ext; exact F.map_id _
  map_comp u v := by apply ObjectProperty.hom_ext; exact F.map_comp _ _

private instance {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.PreservesInjectiveObjects] [F.Additive] : (onInj F).Additive where
  map_add := by intros; apply ObjectProperty.hom_ext; exact F.map_add

@[instance_reducible]
private noncomputable def comparisonOfPreserves {Y X : Scheme.{0}} (f : Y ⟶ X)
    [(pushforward R f).PreservesInjectiveObjects] : GlobalSectionsPushforward R f := by
  let F := pushforward R f
  let S := sections R X
  let T := sections R Y
  let e := cochainComparison R f
  let QY := DerivedCategory.Plus.Q (C := ModuleSheaf R Y)
  let QX := DerivedCategory.Plus.Q (C := ModuleSheaf R X)
  let QM := DerivedCategory.Plus.Q (C := ModuleCat.{1} R)
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R Y)
  let δ := Functor.natTransOfIsRightDerivedFunctorComp e QY QX QM W
    F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit T.rightDerivedFunctorPlusUnit
  let Φ := CochainComplex.Plus.localizerMorphism (ModuleSheaf R Y)
  let P := Φ.functor ⋙ QY
  letI : P.EssSurj := Φ.essSurj_of_hasRightResolutions QY
  have hJ (J : CochainComplex.Plus (InjectiveObject (ModuleSheaf R Y))) :
      IsIso (δ.app (P.obj J)) := by
    refine Functor.isIso_natTransOfIsRightDerivedFunctorComp_app e QY QX QM W
      F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit T.rightDerivedFunctorPlusUnit
      (Φ.functor.obj J) ?_ ?_ ?_
    · exact inferInstanceAs (IsIso (T.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι (ModuleSheaf R Y)).mapCochainComplexPlus.obj J)))
    · exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι (ModuleSheaf R Y)).mapCochainComplexPlus.obj J)))
    · change IsIso (S.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι (ModuleSheaf R X)).mapCochainComplexPlus.obj
          ((onInj F).mapCochainComplexPlus.obj J)))
      infer_instance
  haveI (Z : Derived R Y) : IsIso (δ.app Z) := by
    let J := P.objPreimage Z
    let j := P.objObjPreimageIso Z
    let : IsIso (δ.app (P.obj J)) := hJ J
    exact IsIso.of_isIso_fac_left (δ.naturality j.hom)
  letI : IsIso δ := NatIso.isIso_of_isIso_app δ
  refine ⟨(asIso δ).symm, ?_⟩
  intro K
  have h := Functor.comp_natTransOfIsRightDerivedFunctorComp_app e QY QX QM W
    F.rightDerivedFunctorPlusUnit S.rightDerivedFunctorPlusUnit T.rightDerivedFunctorPlusUnit K
  have fac := reverse_unit_fac (QM.mapIso (cochainSectionsPushforward R f K))
    ((asIso δ).app (QY.obj K)) (T.rightDerivedFunctorPlusUnit.app K)
    (S.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      S.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) h
  exact (Category.assoc (S.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))
    (S.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K))
    ((asIso δ).app (QY.obj K)).inv).symm.trans fac

/-- `RΓ(X, Rf_* -) ≅ RΓ(Y, -)`, compatible with the underived identification. -/
@[instance_reducible]
public def globalSectionsPushforward (R : Type) [CommRing R] {Y X : Scheme.{0}}
    (f : Y ⟶ X) : GlobalSectionsPushforward R f := by
  let := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pullbackAdjunction R f)
  exact comparisonOfPreserves R f

end WantedExt.AlgebraicGeometry.AdicDerivedComparisonsWanted
