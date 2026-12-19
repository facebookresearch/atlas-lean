/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.MapResolution
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
public import Mathlib.CategoryTheory.CommSq

/-!
# Coefficient naturality of exact injective-preserving precomposition

The existing object comparison is computed by a mapped injective resolution.
Its coefficient square uses the actual native comparison map of resolutions,
the canonical complex-composition isomorphism and the two ordinary derived
naturality equations. No comparison or square is supplied as an input.
-/

@[expose] public noncomputable section

universe uC vC uD vD uE vE

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasInjectiveResolutions D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
variable (H : D ⥤ E) [H.Additive]

/-- The mapped-model comparison retains the original coefficient map. -/
@[reassoc]
lemma rightDerivedCompIsoOfPreservesInjectiveObjects_naturality
    {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    ((F ⋙ H).rightDerived n).map f ≫
        (rightDerivedCompIsoOfPreservesInjectiveObjects F H Y n).hom =
      (rightDerivedCompIsoOfPreservesInjectiveObjects F H X n).hom ≫
        (H.rightDerived n).map (F.map f) := by
  let I := injectiveResolution X
  let J := injectiveResolution Y
  let φ := InjectiveResolution.descHom f I J
  let φF := F.mapInjectiveResolutionHom φ
  have hφ : I.ι.f 0 ≫ φ.hom.f 0 = f ≫ J.ι.f 0 :=
    φ.ι_f_zero_comp_hom_f_zero.trans
      (congrArg (fun k : X ⟶ Y => k ≫ J.ι.f 0)
        (CochainComplex.single₀_map_f_zero f))
  have hφF : (F.mapInjectiveResolution I).ι.f 0 ≫ φF.hom.f 0 =
      F.map f ≫ (F.mapInjectiveResolution J).ι.f 0 :=
    φF.ι_f_zero_comp_hom_f_zero.trans
      (congrArg (fun k : F.obj X ⟶ F.obj Y => k ≫ (F.mapInjectiveResolution J).ι.f 0)
        (CochainComplex.single₀_map_f_zero (F.map f)))
  have h₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality
    f I J φ.hom hφ (F ⋙ H) n
  have h₂ := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (F.map f) (F.mapInjectiveResolution I) (F.mapInjectiveResolution J) φF.hom hφF H n
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h₁ h₂
  have h₂inv :
      ((F.mapInjectiveResolution I).isoRightDerivedObj H n).inv ≫
          (H.rightDerived n).map (F.map f) =
        HomologicalComplex.homologyMap
          ((H.mapHomologicalComplex (.up ℕ)).map φF.hom) n ≫
            ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv :=
    (CommSq.horiz_inv
      (f := (F.mapInjectiveResolution I).isoRightDerivedObj H n)
      (i := (F.mapInjectiveResolution J).isoRightDerivedObj H n) ⟨h₂.symm⟩).w
  change ((F.mapInjectiveResolution I).isoRightDerivedObj H n).inv ≫
      (H.rightDerived n).map (F.map f) =
    HomologicalComplex.homologyMap
      ((H.mapHomologicalComplex (.up ℕ)).map
        ((F.mapHomologicalComplex (.up ℕ)).map φ.hom)) n ≫
      ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv at h₂inv
  let c := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H)) (.up ℕ)
  have hc := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (c.hom.naturality φ.hom)
  simp only [HomologicalComplex.homologyMap_comp, Functor.comp_map] at hc
  change HomologicalComplex.homologyMap
      (((F ⋙ H).mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫
        HomologicalComplex.homologyMap (c.hom.app J.cocomplex) n =
    HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n ≫
      HomologicalComplex.homologyMap
        ((H.mapHomologicalComplex (.up ℕ)).map
          ((F.mapHomologicalComplex (.up ℕ)).map φ.hom)) n at hc
  change ((F ⋙ H).rightDerived n).map f ≫
      ((J.isoRightDerivedObj (F ⋙ H) n).hom ≫
        HomologicalComplex.homologyMap (c.hom.app J.cocomplex) n ≫
          ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv) =
    ((I.isoRightDerivedObj (F ⋙ H) n).hom ≫
      HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n ≫
        ((F.mapInjectiveResolution I).isoRightDerivedObj H n).inv) ≫
          (H.rightDerived n).map (F.map f)
  calc
    _ = (I.isoRightDerivedObj (F ⋙ H) n).hom ≫
        HomologicalComplex.homologyMap
          (((F ⋙ H).mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫
        HomologicalComplex.homologyMap (c.hom.app J.cocomplex) n ≫
          ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv := by
      simpa only [Category.assoc] using
        congrArg (fun g => g ≫ HomologicalComplex.homologyMap (c.hom.app J.cocomplex) n ≫
          ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv) h₁
    _ = (I.isoRightDerivedObj (F ⋙ H) n).hom ≫
        HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n ≫
        HomologicalComplex.homologyMap
          ((H.mapHomologicalComplex (.up ℕ)).map
            ((F.mapHomologicalComplex (.up ℕ)).map φ.hom)) n ≫
          ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv := by
      exact (congrArg (fun g => (I.isoRightDerivedObj (F ⋙ H) n).hom ≫ g)
        (Category.assoc
          (HomologicalComplex.homologyMap
            (((F ⋙ H).mapHomologicalComplex (.up ℕ)).map φ.hom) n)
          (HomologicalComplex.homologyMap (c.hom.app J.cocomplex) n)
          ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv).symm).trans
            ((congrArg (fun g => (I.isoRightDerivedObj (F ⋙ H) n).hom ≫ g ≫
              ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv) hc).trans
                (congrArg (fun g => (I.isoRightDerivedObj (F ⋙ H) n).hom ≫ g)
                  (Category.assoc
                    (HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n)
                    (HomologicalComplex.homologyMap
                      ((H.mapHomologicalComplex (.up ℕ)).map
                        ((F.mapHomologicalComplex (.up ℕ)).map φ.hom)) n)
                    ((F.mapInjectiveResolution J).isoRightDerivedObj H n).inv)))
    _ = _ := by
      exact (congrArg (fun g => (I.isoRightDerivedObj (F ⋙ H) n).hom ≫
        HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n ≫ g) h₂inv.symm).trans
          ((congrArg (fun g => (I.isoRightDerivedObj (F ⋙ H) n).hom ≫ g)
            (Category.assoc
              (HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n)
              ((F.mapInjectiveResolution I).isoRightDerivedObj H n).inv
              ((H.rightDerived n).map (F.map f))).symm).trans
                (Category.assoc (I.isoRightDerivedObj (F ⋙ H) n).hom
                  (HomologicalComplex.homologyMap (c.hom.app I.cocomplex) n ≫
                    ((F.mapInjectiveResolution I).isoRightDerivedObj H n).inv)
                  ((H.rightDerived n).map (F.map f))).symm)

end CategoryTheory.Functor
