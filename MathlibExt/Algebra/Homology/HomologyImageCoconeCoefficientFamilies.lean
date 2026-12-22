/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologyImageCoconeCoefficients

/-!
# Noninvertible coefficient transformations of homology-image cocone diagrams

Every natural coefficient transformation gives compatible chain maps of
the mapped original cocones. Their native image maps commute with the exact
coefficient comparisons. Arbitrary coefficient families therefore give image
diagram functors, and pointwise exact coefficients give a natural isomorphism to
native postcomposition of the original image diagram. Identities and composites
use the original compatible image-map laws.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uJ vJ uK vK uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J] {ι : Type uI} {c : ComplexShape ι}
  {F : J ⥤ HomologicalComplex C c}

section CoefficientTransformations

variable (Φ Ψ : C ⥤ D) [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]

/-- A coefficient transformation gives the square of mapped original cocone legs. -/
theorem homologyImageCoefficient_transformation_compatible
    (s : Cocone F) (α : Φ ⟶ Ψ) (j : J) :
    (Functor.whiskerLeft F (α.mapHomologicalComplex c)).app j ≫
        ((Ψ.mapHomologicalComplex c).mapCocone s).ι.app j =
      ((Φ.mapHomologicalComplex c).mapCocone s).ι.app j ≫
        (α.mapHomologicalComplex c).app s.pt :=
  ((α.mapHomologicalComplex c).naturality (s.ι.app j)).symm

variable [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]

/-- Exact coefficient comparisons commute with arbitrary natural coefficient transformations. -/
@[reassoc]
theorem homologyImageCoefficientIso_transformation_naturality
    (s : Cocone F) (α : Φ ⟶ Ψ) (i : ι) :
    homologyImageMap ((Φ.mapHomologicalComplex c).mapCocone s)
        ((Ψ.mapHomologicalComplex c).mapCocone s)
        (Functor.whiskerLeft F (α.mapHomologicalComplex c))
        ((α.mapHomologicalComplex c).app s.pt)
        (fun j ↦ homologyImageCoefficient_transformation_compatible Φ Ψ s α j) i ≫
        (homologyImageCoefficientIso Ψ s i).hom =
      (homologyImageCoefficientIso Φ s i).hom ≫
        Functor.whiskerLeft (homologyImageDiagram s i) α := by
  apply NatTrans.ext
  funext j
  let sΦ := (Φ.mapHomologicalComplex c).mapCocone s
  let sΨ := (Ψ.mapHomologicalComplex c).mapCocone s
  let m := homologyImageMap sΦ sΨ (Functor.whiskerLeft F (α.mapHomologicalComplex c))
    ((α.mapHomologicalComplex c).app s.pt)
    (fun j ↦ homologyImageCoefficient_transformation_compatible Φ Ψ s α j) i
  change m.app j ≫ (homologyImageCoefficientIso Ψ s i).hom.app j =
    (homologyImageCoefficientIso Φ s i).hom.app j ≫ α.app ((homologyImageDiagram s i).obj j)
  apply (cancel_mono (Ψ.map ((homologyImageInclusion s i).app j))).1
  have hα := mapHomologyFunctorIso_naturality_transformation s.pt i Φ Ψ α
  change homologyMap ((α.mapHomologicalComplex c).app s.pt) i ≫
      (mapHomologyFunctorIso i Ψ).hom.app s.pt =
    (mapHomologyFunctorIso i Φ).hom.app s.pt ≫ α.app (s.pt.homology i) at hα
  calc
    (m.app j ≫ (homologyImageCoefficientIso Ψ s i).hom.app j) ≫
        Ψ.map ((homologyImageInclusion s i).app j) =
        m.app j ≫ ((homologyImageInclusion sΨ i).app j ≫
          (mapHomologyFunctorIso i Ψ).hom.app s.pt) := by
      rw [Category.assoc, homologyImageCoefficientIso_hom_inclusion_app]
    _ = ((homologyImageInclusion sΦ i).app j ≫
        homologyMap ((α.mapHomologicalComplex c).app s.pt) i) ≫
        (mapHomologyFunctorIso i Ψ).hom.app s.pt := by
      rw [← Category.assoc, homologyImageMap_inclusion_app]
    _ = (homologyImageInclusion sΦ i).app j ≫
        ((mapHomologyFunctorIso i Φ).hom.app s.pt ≫ α.app (s.pt.homology i)) := by
      rw [Category.assoc, hα]
    _ = ((homologyImageCoefficientIso Φ s i).hom.app j ≫
        Φ.map ((homologyImageInclusion s i).app j)) ≫ α.app (s.pt.homology i) := by
      rw [← Category.assoc, homologyImageCoefficientIso_hom_inclusion_app]
    _ = (homologyImageCoefficientIso Φ s i).hom.app j ≫
        (α.app ((homologyImageDiagram s i).obj j) ≫
          Ψ.map ((homologyImageInclusion s i).app j)) := by
      rw [Category.assoc, α.naturality]
    _ = ((homologyImageCoefficientIso Φ s i).hom.app j ≫
        α.app ((homologyImageDiagram s i).obj j)) ≫
        Ψ.map ((homologyImageInclusion s i).app j) := by
      rw [Category.assoc]

end CoefficientTransformations

section CoefficientFamilies

variable {K : Type uK} [Category.{vK} K] (P : K ⥤ C ⥤ D)
  [∀ k : K, (P.obj k).PreservesZeroMorphisms]

/-- A coefficient family acts on the native images of the original mapped cocones. -/
def homologyImageCoefficientFamily (s : Cocone F) (i : ι) : K ⥤ J ⥤ D where
  obj k := homologyImageDiagram (((P.obj k).mapHomologicalComplex c).mapCocone s) i
  map {k l} f := homologyImageMap
    (((P.obj k).mapHomologicalComplex c).mapCocone s)
    (((P.obj l).mapHomologicalComplex c).mapCocone s)
    (Functor.whiskerLeft F ((P.map f).mapHomologicalComplex c))
    (((P.map f).mapHomologicalComplex c).app s.pt)
    (fun j ↦ homologyImageCoefficient_transformation_compatible
      (P.obj k) (P.obj l) s (P.map f) j) i
  map_id k := by
    simpa only [P.map_id, NatTrans.mapHomologicalComplex_id, Functor.whiskerLeft_id] using
      homologyImageMap_id (((P.obj k).mapHomologicalComplex c).mapCocone s) i
  map_comp {k l m} f g := by
    simp only [P.map_comp, NatTrans.mapHomologicalComplex_comp,
      Functor.whiskerLeft_comp, NatTrans.comp_app]
    exact (homologyImageMap_comp
      (((P.obj k).mapHomologicalComplex c).mapCocone s)
      (((P.obj l).mapHomologicalComplex c).mapCocone s)
      (((P.obj m).mapHomologicalComplex c).mapCocone s)
      (Functor.whiskerLeft F ((P.map f).mapHomologicalComplex c))
      (Functor.whiskerLeft F ((P.map g).mapHomologicalComplex c))
      (((P.map f).mapHomologicalComplex c).app s.pt)
      (((P.map g).mapHomologicalComplex c).app s.pt)
      (fun j ↦ homologyImageCoefficient_transformation_compatible
        (P.obj k) (P.obj l) s (P.map f) j)
      (fun j ↦ homologyImageCoefficient_transformation_compatible
        (P.obj l) (P.obj m) s (P.map g) j) i).symm

variable [∀ k : K, PreservesFiniteLimits (P.obj k)]
  [∀ k : K, PreservesFiniteColimits (P.obj k)]

/-- Pointwise exact coefficient families commute naturally with the original image diagram. -/
def homologyImageCoefficientFamilyIso (s : Cocone F) (i : ι) :
    homologyImageCoefficientFamily P s i ≅
      P ⋙ Functor.whiskeringRight J C D ⋙
        (evaluation (J ⥤ C) (J ⥤ D)).obj (homologyImageDiagram s i) :=
  NatIso.ofComponents (fun k ↦ homologyImageCoefficientIso (P.obj k) s i)
    (fun {k l} f ↦ homologyImageCoefficientIso_transformation_naturality
      (P.obj k) (P.obj l) s (P.map f) i)

end CoefficientFamilies

end HomologicalComplex
