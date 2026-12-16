/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedContracts
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Derived sections of a pro-étale direct image

For a morphism of schemes `f : Y ⟶ X`, taking derived global sections on `X` after derived
pushforward gives derived global sections on `Y`, on bounded-below complexes of pro-étale
sheaves of modules. The comparison is normalized by the degreewise identification of sections
of `f_* F` on `X` with sections of `F` on `Y`.

Inverse image preserves monomorphisms, so its right adjoint preserves injectives. Thus the
canonical derived comparison is invertible on complexes of injectives, and hence on every
bounded-below derived object. This does not require direct image to be exact.

References: Stacks Project, Tag 0D6E (composition of derived direct images);
Bhatt–Scholze, *The pro-étale topology for schemes*, §5 (the pro-étale setting).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage

open _root_.CategoryTheory _root_.AlgebraicGeometry
open AdicDerivedContracts ProEtaleCohomologyFunctoriality

attribute [local instance] HasDerivedCategory.standard

/-- For bounded-below complexes of pro-étale sheaves of `R`-modules, `RΓ(X, Rf_* -) ≅ RΓ(Y, -)`.
On each complex the isomorphism agrees with the underived identification through the derived units.
-/
@[instance_reducible]
def globalSectionsPushforward (R : Type) [CommRing R] {Y X : Scheme.{0}}
    (f : Y ⟶ X) : GlobalSectionsPushforward R f := by
  letI := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pullbackAdjunction R f)
  let F := pushforward R f
  let S := sections R X
  let T := sections R Y
  let e : F.mapCochainComplexPlus ⋙ S.mapCochainComplexPlus ≅ T.mapCochainComplexPlus :=
    NatIso.ofComponents (cochainSectionsPushforward R f) (by
      intro K L u
      apply (CochainComplex.Plus.ι (ModuleCat.{1} R)).map_injective
      exact ((Functor.mapHomologicalComplexCompIso (sectionsPushforward R f)
        (.up ℤ)).hom.naturality u.hom))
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
    · let I := (isInjective (ModuleSheaf R X)).lift (InjectiveObject.ι (ModuleSheaf R Y) ⋙ F)
          (fun A ↦ F.injective_obj_of_injective A.property)
      change IsIso (S.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι (ModuleSheaf R X)).mapCochainComplexPlus.obj
          (I.mapCochainComplexPlus.obj J)))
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
  let i := QM.mapIso (cochainSectionsPushforward R f K)
  let j := (asIso δ).app (QY.obj K)
  let a := T.rightDerivedFunctorPlusUnit.app K
  let b := S.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let c := S.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  have fac : i.inv ≫ (b ≫ c) = a ≫ j.hom := h.symm
  exact (Category.assoc b c j.inv).symm.trans <| j.comp_inv_eq.mpr <|
    (i.inv_comp_eq.mp fac).trans (Category.assoc i.hom a j.hom).symm

end MathlibExt.AlgebraicGeometry.AdicDerivedSectionsDirectImage
