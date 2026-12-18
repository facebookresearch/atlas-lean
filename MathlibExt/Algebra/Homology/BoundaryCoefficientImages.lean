/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.BoundaryImageFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

/-!
# Coefficient comparisons for the actual outgoing images

The comparison from the image of a mapped differential into the mapped original
image needs preservation of its mono inclusion. It becomes an isomorphism when
the mapped image projection is also epi. Both maps are constructed from native
image factorizations, rather than supplied as coefficient comparison outcomes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι}
  (F : C ⥤ D) [F.Additive]

/-- The mapped original image is a mono factorization when its inclusion stays mono. -/
def mappedOutgoingImageFactorisation (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))] : MonoFactorisation (F.map (L.dFrom j)) where
  I := F.obj (L.boundaryFrom j)
  m := F.map (image.ι (L.dFrom j))
  e := F.map (factorThruImage (L.dFrom j))
  fac := by rw [← F.map_comp, image.fac]

/-- Native image universality gives this comparison without an epi assumption. -/
def boundaryCoefficientComparison (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))] :
    ((F.mapHomologicalComplex c).obj L).boundaryFrom j ⟶ F.obj (L.boundaryFrom j) :=
  image.lift (mappedOutgoingImageFactorisation F L j)

@[reassoc (attr := simp)]
theorem boundaryCoefficientComparison_ι (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))] :
    boundaryCoefficientComparison F L j ≫ F.map (image.ι (L.dFrom j)) =
      image.ι (((F.mapHomologicalComplex c).obj L).dFrom j) :=
  image.lift_fac (mappedOutgoingImageFactorisation F L j)

@[reassoc (attr := simp)]
theorem factor_boundaryCoefficientComparison (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))] :
    factorThruImage (((F.mapHomologicalComplex c).obj L).dFrom j) ≫
        boundaryCoefficientComparison F L j = F.map (factorThruImage (L.dFrom j)) :=
  image.fac_lift (mappedOutgoingImageFactorisation F L j)

/-- The weak comparison follows the actual outgoing differential squares. -/
@[reassoc]
theorem boundaryCoefficientComparison_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Mono (F.map (image.ι (L'.dFrom j)))] :
    boundaryFromMap ((F.mapHomologicalComplex c).map f) j ≫
        boundaryCoefficientComparison F L' j =
      boundaryCoefficientComparison F L j ≫ F.map (boundaryFromMap f j) := by
  apply (cancel_mono (F.map (image.ι (L'.dFrom j)))).1
  simp only [Category.assoc, boundaryCoefficientComparison_ι, boundaryFromMap_ι]
  rw [← F.map_comp, boundaryFromMap_ι, F.map_comp,
    ← Category.assoc, boundaryCoefficientComparison_ι]
  rfl

/-- Global mono preservation packages the weak comparisons naturally. -/
def boundaryCoefficientNatTrans [F.PreservesMonomorphisms] (c : ComplexShape ι) (j : ι) :
    F.mapHomologicalComplex c ⋙ outgoingBoundaryFunctor D c j ⟶
      outgoingBoundaryFunctor C c j ⋙ F where
  app L := boundaryCoefficientComparison F L j
  naturality _ _ f := boundaryCoefficientComparison_naturality F f j

/-- The original mapped image factorization is strong epi-mono under the actual local hypotheses. -/
def mappedOutgoingStrongImageFactorisation (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    StrongEpiMonoFactorisation (F.map (L.dFrom j)) where
  __ := mappedOutgoingImageFactorisation F L j
  e_strong_epi := @strongEpi_of_epi D _ _ _ _ _ inferInstance

/-- Actual mono/epi preservation earns an isomorphism with the mapped differential image. -/
def boundaryCoefficientIso (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    F.obj (L.boundaryFrom j) ≅ ((F.mapHomologicalComplex c).obj L).boundaryFrom j :=
  (IsImage.isoExt (Image.isImage (F.map (L.dFrom j)))
    (mappedOutgoingStrongImageFactorisation F L j).toMonoIsImage).symm

@[reassoc (attr := simp)]
theorem boundaryCoefficientIso_hom_ι (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (boundaryCoefficientIso F L j).hom ≫
        image.ι (((F.mapHomologicalComplex c).obj L).dFrom j) =
      F.map (image.ι (L.dFrom j)) :=
  IsImage.isoExt_inv_m _ _

@[reassoc (attr := simp)]
theorem boundaryCoefficientIso_inv_map_ι (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    (boundaryCoefficientIso F L j).inv ≫ F.map (image.ι (L.dFrom j)) =
      image.ι (((F.mapHomologicalComplex c).obj L).dFrom j) :=
  IsImage.isoExt_hom_m _ _

/-- The weak comparison is the inverse of the earned image isomorphism. -/
theorem boundaryCoefficientComparison_eq_inv (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    boundaryCoefficientComparison F L j = (boundaryCoefficientIso F L j).inv := by
  apply (cancel_mono (F.map (image.ι (L.dFrom j)))).1
  rw [boundaryCoefficientComparison_ι, boundaryCoefficientIso_inv_map_ι]

@[reassoc (attr := simp)]
theorem map_factor_boundaryCoefficientIso (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))] :
    F.map (factorThruImage (L.dFrom j)) ≫ (boundaryCoefficientIso F L j).hom =
      factorThruImage (((F.mapHomologicalComplex c).obj L).dFrom j) := by
  apply (cancel_mono (image.ι (((F.mapHomologicalComplex c).obj L).dFrom j))).1
  rw [Category.assoc, boundaryCoefficientIso_hom_ι, ← F.map_comp, image.fac, image.fac]
  rfl

/-- Naturality retains both original image projections and inclusions. -/
@[reassoc]
theorem boundaryCoefficientIso_naturality {L L' : HomologicalComplex C c}
    (f : L ⟶ L') (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))]
    [Mono (F.map (image.ι (L'.dFrom j)))]
    [Epi (F.map (factorThruImage (L'.dFrom j)))] :
    F.map (boundaryFromMap f j) ≫ (boundaryCoefficientIso F L' j).hom =
      (boundaryCoefficientIso F L j).hom ≫
        boundaryFromMap ((F.mapHomologicalComplex c).map f) j := by
  apply (cancel_mono (image.ι (((F.mapHomologicalComplex c).obj L').dFrom j))).1
  simp only [Category.assoc, boundaryCoefficientIso_hom_ι, boundaryFromMap_ι,
    boundaryCoefficientIso_hom_ι_assoc]
  change F.map (boundaryFromMap f j) ≫ F.map (image.ι (L'.dFrom j)) =
    F.map (image.ι (L.dFrom j)) ≫ F.map (f.next j)
  rw [← F.map_comp, boundaryFromMap_ι, F.map_comp]

/-- A functor preserving monos and epis has a natural outgoing-image isomorphism. -/
def boundaryCoefficientNatIso [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (c : ComplexShape ι) (j : ι) :
    outgoingBoundaryFunctor C c j ⋙ F ≅
      F.mapHomologicalComplex c ⋙ outgoingBoundaryFunctor D c j :=
  NatIso.ofComponents (fun L => boundaryCoefficientIso F L j)
    (fun f => boundaryCoefficientIso_naturality F f j)

section CoefficientNaturality

variable {F} {G : C ⥤ D} [G.Additive]

/-- Coefficient transformations act on the actual mapped images through their native complex maps. -/
@[reassoc]
theorem boundaryCoefficientIso_coefficient_naturality (α : F ⟶ G)
    (L : HomologicalComplex C c) (j : ι)
    [Mono (F.map (image.ι (L.dFrom j)))]
    [Epi (F.map (factorThruImage (L.dFrom j)))]
    [Mono (G.map (image.ι (L.dFrom j)))]
    [Epi (G.map (factorThruImage (L.dFrom j)))] :
    α.app (L.boundaryFrom j) ≫ (boundaryCoefficientIso G L j).hom =
      (boundaryCoefficientIso F L j).hom ≫
        boundaryFromMap ((NatTrans.mapHomologicalComplex α c).app L) j := by
  apply (cancel_mono (image.ι (((G.mapHomologicalComplex c).obj L).dFrom j))).1
  simp only [Category.assoc, boundaryCoefficientIso_hom_ι, boundaryFromMap_ι,
    boundaryCoefficientIso_hom_ι_assoc]
  exact (α.naturality (image.ι (L.dFrom j))).symm

end CoefficientNaturality

section Composition

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (G : D ⥤ E) [G.Additive]

/-- The native coefficient-composition chart identifies the actual mapped complexes. -/
def coefficientComplexCompIso (L : HomologicalComplex C c) :
    (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj L) ≅
      ((F ⋙ G).mapHomologicalComplex c).obj L :=
  (Functor.mapHomologicalComplexCompIso (F := F) (G := G)
    (H := F ⋙ G) (Iso.refl (F ⋙ G)) c).app L

@[simp] theorem coefficientComplexCompIso_hom_f (L : HomologicalComplex C c) (i : ι) :
    (coefficientComplexCompIso F G L).hom.f i = 𝟙 _ := rfl

@[simp] theorem coefficientComplexCompIso_inv_f (L : HomologicalComplex C c) (i : ι) :
    (coefficientComplexCompIso F G L).inv.f i = 𝟙 _ := rfl

/-- Successive coefficient-image comparisons agree with the independently composed functor. -/
@[reassoc]
theorem boundaryCoefficientIso_comp
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    [G.PreservesMonomorphisms] [G.PreservesEpimorphisms]
    (L : HomologicalComplex C c) (j : ι) :
    G.map (boundaryCoefficientIso F L j).hom ≫
        (boundaryCoefficientIso G ((F.mapHomologicalComplex c).obj L) j).hom ≫
        (boundaryFromIso (coefficientComplexCompIso F G L) j).hom =
      (boundaryCoefficientIso (F ⋙ G) L j).hom := by
  apply (cancel_mono (image.ι ((((F ⋙ G).mapHomologicalComplex c).obj L).dFrom j))).1
  simp only [Category.assoc, boundaryFromIso_hom_ι, Hom.next,
    coefficientComplexCompIso_hom_f, Category.comp_id,
    boundaryCoefficientIso_hom_ι, boundaryCoefficientIso_hom_ι_assoc]
  rw [← G.map_comp, boundaryCoefficientIso_hom_ι]
  rfl

end Composition

/-- The identity coefficient comparison respects the native identity-complex chart. -/
@[reassoc]
theorem boundaryCoefficientIso_id (L : HomologicalComplex C c) (j : ι) :
    (boundaryCoefficientIso (𝟭 C) L j).hom ≫
        (boundaryFromIso ((Functor.mapHomologicalComplexIdIso C c).app L) j).hom =
      𝟙 (L.boundaryFrom j) := by
  apply (cancel_mono (image.ι (L.dFrom j))).1
  rw [Category.assoc, boundaryFromIso_hom_ι]
  change (boundaryCoefficientIso (𝟭 C) L j).hom ≫
    image.ι ((((𝟭 C).mapHomologicalComplex c).obj L).dFrom j) ≫ 𝟙 _ = _
  rw [Category.comp_id, boundaryCoefficientIso_hom_ι, Category.id_comp]
  rfl

end HomologicalComplex

end
