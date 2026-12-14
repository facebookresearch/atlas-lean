/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotient
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact coefficient transport of a quotient of nested images

For two arbitrary composable arrows `A → B → T`, the original inclusion
`image (a ≫ b) → image b` has a cokernel. A map of the three objects induces
its cokernel map from the two original commuting squares. An exact coefficient
functor carries this quotient to the quotient of the images of its actual
mapped arrows.

The transport is characterized on the original map from `B`: the image
epimorphism followed by the cokernel projection. This characterization proves
the coefficient square for arbitrary maps of the three objects, including
noninvertible maps. No exactness of `A → B → T`, or comparison map as input,
is required. Only finite limits and finite colimits are preserved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe vC vD uC uD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

section Maps

variable {A B T A' B' T' : C}
  (a : A ⟶ B) (b : B ⟶ T) (a' : A' ⟶ B') (b' : B' ⟶ T')
  (u : A ⟶ A') (v : B ⟶ B') (w : T ⟶ T')
  (ha : a ≫ v = u ≫ a') (hb : b ≫ w = v ≫ b')

/-- Two original commuting squares induce the map of the nested-image
quotients; the square between the two image inclusions is proved. -/
def imageCompCokernelMap :
    cokernel (imageCompMap a b) ⟶ cokernel (imageCompMap a' b') := by
  have hab : (a ≫ b) ≫ w = u ≫ (a' ≫ b') := by
    calc
      _ = a ≫ (v ≫ b') := by rw [Category.assoc, hb]
      _ = (u ≫ a') ≫ b' := by rw [← Category.assoc, ha]
      _ = _ := Category.assoc _ _ _
  let c : Arrow.mk (a ≫ b) ⟶ Arrow.mk (a' ≫ b') := Arrow.homMk' u w hab.symm
  let d : Arrow.mk b ⟶ Arrow.mk b' := Arrow.homMk' v w hb.symm
  have h : imageCompMap a b ≫ image.map d = image.map c ≫ imageCompMap a' b' := by
    apply (cancel_mono (image.ι b')).1
    calc
      (imageCompMap a b ≫ image.map d) ≫ image.ι b' =
          image.ι (a ≫ b) ≫ w := by
        rw [Category.assoc, image.map_ι, ← Category.assoc, imageCompMap_ι]
      _ = (image.map c ≫ imageCompMap a' b') ≫ image.ι b' := by
        rw [Category.assoc, imageCompMap_ι, image.map_ι]
  exact cokernel.map _ _ (image.map c) (image.map d) h

/-- The induced quotient map computes on the original image epimorphism
and the original cokernel projection. -/
@[reassoc]
theorem imageCompCokernelMap_projection :
    factorThruImage b ≫ cokernel.π (imageCompMap a b) ≫
        imageCompCokernelMap a b a' b' u v w ha hb =
      v ≫ factorThruImage b' ≫ cokernel.π (imageCompMap a' b') := by
  dsimp only [imageCompCokernelMap]
  rw [cokernel.π_desc, ← Category.assoc, image.factor_map]
  simp only [Arrow.homMk'_left, Category.assoc]

end Maps

section Coefficients

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A B T : C} (a : A ⟶ B) (b : B ⟶ T)

/-- The native image comparison for the original composite has the actual
composite of the mapped arrows as its target. Its factorization is mapped
from the original composite, without a chosen equality of image objects. -/
def imageCompositeTargetIso : F.obj (image (a ≫ b)) ≅ image (F.map a ≫ F.map b) := by
  letI : Epi (F.map (factorThruImage (a ≫ b))) :=
    preserves_epi_of_preservesColimit F (factorThruImage (a ≫ b))
  letI : StrongEpi (F.map (factorThruImage (a ≫ b))) := strongEpi_of_epi _
  letI : Mono (F.map (image.ι (a ≫ b))) :=
    preserves_mono_of_preservesLimit F (image.ι (a ≫ b))
  exact image.isoStrongEpiMono (F.map (factorThruImage (a ≫ b)))
    (F.map (image.ι (a ≫ b))) (by rw [← F.map_comp, image.fac, F.map_comp])

/-- The composite-image comparison retains the original inclusion. -/
@[reassoc]
theorem imageCompositeTargetIso_hom_ι :
    (imageCompositeTargetIso F a b).hom ≫ image.ι (F.map a ≫ F.map b) =
      F.map (image.ι (a ≫ b)) := by
  dsimp only [imageCompositeTargetIso]
  exact image.isoStrongEpiMono_hom_comp_ι _ _ _

/-- The two native image comparisons intertwine the original inclusion of
nested images and the inclusion for the actual mapped arrows. -/
@[reassoc]
theorem imageCompMap_target :
    F.map (imageCompMap a b) ≫ (PreservesImage.iso F b).inv =
      (imageCompositeTargetIso F a b).hom ≫ imageCompMap (F.map a) (F.map b) := by
  apply (cancel_mono (image.ι (F.map b))).1
  simp only [Category.assoc, PreservesImage.inv_comp_image_ι_map,
    ← Functor.map_comp, imageCompMap_ι, imageCompositeTargetIso_hom_ι]

variable [F.PreservesZeroMorphisms]

/-- The original nested-image quotient is transported using native
preservation of its cokernel and the two native image comparisons. -/
def imageCompCokernelTargetIso :
    F.obj (cokernel (imageCompMap a b)) ≅
      cokernel (imageCompMap (F.map a) (F.map b)) :=
  PreservesCokernel.iso F (imageCompMap a b) ≪≫
    cokernel.mapIso _ _ (imageCompositeTargetIso F a b) (PreservesImage.iso F b).symm
      (by exact imageCompMap_target F a b)

/-- The coefficient transport preserves the original quotient projection,
using the native image comparison on its source. -/
@[reassoc]
theorem imageCompCokernelTargetIso_π :
    F.map (cokernel.π (imageCompMap a b)) ≫ (imageCompCokernelTargetIso F a b).hom =
      (PreservesImage.iso F b).inv ≫ cokernel.π (imageCompMap (F.map a) (F.map b)) := by
  dsimp only [imageCompCokernelTargetIso, Iso.trans_hom]
  rw [PreservesCokernel.π_iso_hom_assoc]
  exact cokernel.π_desc _ _ _

/-- On the original input object, the exact coefficient transport computes
as the image epimorphism and quotient projection of the actual mapped arrow. -/
@[reassoc]
theorem imageCompCokernelTargetIso_projection :
    F.map (factorThruImage b ≫ cokernel.π (imageCompMap a b)) ≫
        (imageCompCokernelTargetIso F a b).hom =
      factorThruImage (F.map b) ≫ cokernel.π (imageCompMap (F.map a) (F.map b)) := by
  rw [F.map_comp, Category.assoc, imageCompCokernelTargetIso_π,
    ← PreservesImage.factorThruImage_comp_hom_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable {A' B' T' : C} (a' : A' ⟶ B') (b' : B' ⟶ T')
  (u : A ⟶ A') (v : B ⟶ B') (w : T ⟶ T')
  (ha : a ≫ v = u ≫ a') (hb : b ≫ w = v ≫ b')

/-- Coefficient transport commutes with a map of the three original
objects. Both quotient maps come from the original two squares. -/
@[reassoc]
theorem imageCompCokernelTargetIso_naturality :
    F.map (imageCompCokernelMap a b a' b' u v w ha hb) ≫
        (imageCompCokernelTargetIso F a' b').hom =
      (imageCompCokernelTargetIso F a b).hom ≫
        imageCompCokernelMap (F.map a) (F.map b) (F.map a') (F.map b')
          (F.map u) (F.map v) (F.map w)
          (by simpa only [Functor.map_comp] using congrArg F.map ha)
          (by simpa only [Functor.map_comp] using congrArg F.map hb) := by
  let π := factorThruImage b ≫ cokernel.π (imageCompMap a b)
  let π' := factorThruImage b' ≫ cokernel.π (imageCompMap a' b')
  let πF := factorThruImage (F.map b) ≫
    cokernel.π (imageCompMap (F.map a) (F.map b))
  let πF' := factorThruImage (F.map b') ≫
    cokernel.π (imageCompMap (F.map a') (F.map b'))
  let m := imageCompCokernelMap a b a' b' u v w ha hb
  let mF := imageCompCokernelMap (F.map a) (F.map b) (F.map a') (F.map b')
    (F.map u) (F.map v) (F.map w)
    (by simpa only [Functor.map_comp] using congrArg F.map ha)
    (by simpa only [Functor.map_comp] using congrArg F.map hb)
  letI : Epi (F.map π) := preserves_epi_of_preservesColimit F π
  apply (cancel_epi (F.map π)).1
  change F.map π ≫ (F.map m ≫ (imageCompCokernelTargetIso F a' b').hom) =
    F.map π ≫ ((imageCompCokernelTargetIso F a b).hom ≫ mF)
  calc
    _ = F.map v ≫ F.map π' ≫ (imageCompCokernelTargetIso F a' b').hom := by
      rw [← Category.assoc, ← F.map_comp]
      rw [Category.assoc, imageCompCokernelMap_projection, F.map_comp, Category.assoc]
    _ = F.map v ≫ πF' := by rw [imageCompCokernelTargetIso_projection]
    _ = πF ≫ mF := by rw [Category.assoc, imageCompCokernelMap_projection]
    _ = _ := by rw [← Category.assoc, imageCompCokernelTargetIso_projection]

end Coefficients

end CategoryTheory
