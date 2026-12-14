/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageCompCokernelTarget

/-!
# The nested-image quotient of a monic outer arrow

For `a : A ⟶ B` and a monomorphism `b : B ⟶ T`, the image epimorphism of `b`
is an isomorphism. The native cokernel map therefore identifies `cokernel a`
with the cokernel of `image (a ≫ b) ⟶ image b`. Its original projection fixes
the comparison and its naturality under arbitrary maps of the three objects.

Exact coefficient transport through this image presentation is the native
cokernel comparison. No monomorphism assumption is needed on `a`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A B T : C}

/-- A monic outer arrow presents the original cokernel as a nested-image quotient. -/
def imageCompCokernelMonoIso (a : A ⟶ B) (b : B ⟶ T) [Mono b] :
    cokernel a ≅ cokernel (imageCompMap a b) := by
  let e : B ≅ image b := image.isoStrongEpiMono (𝟙 B) b (by simp)
  have he : e.hom = factorThruImage b := by
    apply (cancel_mono (image.ι b)).1
    simp only [e, image.isoStrongEpiMono_hom_comp_ι, image.fac]
  letI : IsIso (factorThruImage b) := by
    rw [← he]
    infer_instance
  exact asIso (cokernel.map a (imageCompMap a b)
    (factorThruImage (a ≫ b)) (factorThruImage b)
    (factorThruImage_imageCompMap a b).symm)

/-- The comparison reads the original middle object through its image epimorphism. -/
@[reassoc]
theorem imageCompCokernelMonoIso_π (a : A ⟶ B) (b : B ⟶ T) [Mono b] :
    cokernel.π a ≫ (imageCompCokernelMonoIso a b).hom =
      factorThruImage b ≫ cokernel.π (imageCompMap a b) := by
  change cokernel.π a ≫ cokernel.map a (imageCompMap a b)
    (factorThruImage (a ≫ b)) (factorThruImage b)
    (factorThruImage_imageCompMap a b).symm = _
  exact cokernel.π_desc _ _ _

/-- The inverse reader recovers the original cokernel projection. -/
@[reassoc]
theorem imageCompCokernelMonoIso_inverse_projection
    (a : A ⟶ B) (b : B ⟶ T) [Mono b] :
    factorThruImage b ≫ cokernel.π (imageCompMap a b) ≫
        (imageCompCokernelMonoIso a b).inv = cokernel.π a := by
  have h := congrArg (fun f => f ≫ (imageCompCokernelMonoIso a b).inv)
    (imageCompCokernelMonoIso_π a b)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

section Maps

variable {A' B' T' : C}
  (a : A ⟶ B) (b : B ⟶ T) (a' : A' ⟶ B') (b' : B' ⟶ T')
  [Mono b] [Mono b'] (u : A ⟶ A') (v : B ⟶ B') (w : T ⟶ T')
  (ha : a ≫ v = u ≫ a') (hb : b ≫ w = v ≫ b')

/-- The two original commuting squares determine the natural cokernel comparison. -/
@[reassoc]
theorem imageCompCokernelMonoIso_naturality :
    cokernel.map a a' u v ha ≫ (imageCompCokernelMonoIso a' b').hom =
      (imageCompCokernelMonoIso a b).hom ≫
        imageCompCokernelMap a b a' b' u v w ha hb := by
  apply (cancel_epi (cokernel.π a)).1
  simpa only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    imageCompCokernelMonoIso_π, imageCompCokernelMonoIso_π_assoc] using
      (imageCompCokernelMap_projection a b a' b' u v w ha hb).symm

/-- The same native maps commute with the inverse presentation. -/
@[reassoc]
theorem imageCompCokernelMonoIso_inverse_naturality :
    imageCompCokernelMap a b a' b' u v w ha hb ≫
        (imageCompCokernelMonoIso a' b').inv =
      (imageCompCokernelMonoIso a b).inv ≫ cokernel.map a a' u v ha := by
  have h := congrArg (fun f => (imageCompCokernelMonoIso a b).inv ≫ f ≫
    (imageCompCokernelMonoIso a' b').inv)
      (imageCompCokernelMonoIso_naturality a b a' b' u v w ha hb)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

end Maps

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesZeroMorphisms] (a : A ⟶ B) (b : B ⟶ T) [Mono b]

local instance imageCompCokernelMappedOuter_mono : Mono (F.map b) :=
  preserves_mono_of_preservesLimit F b

/-- Transport through the nested-image model agrees with the native cokernel comparison. -/
theorem imageCompCokernelMonoIso_mapFunctor :
    F.mapIso (imageCompCokernelMonoIso a b) ≪≫
        imageCompCokernelTargetIso F a b ≪≫
        (imageCompCokernelMonoIso (F.map a) (F.map b)).symm =
      PreservesCokernel.iso F a := by
  letI : Epi (F.map (cokernel.π a)) :=
    preserves_epi_of_preservesColimit F (cokernel.π a)
  apply Iso.ext
  apply (cancel_epi (F.map (cokernel.π a))).1
  calc
    F.map (cokernel.π a) ≫
        (F.mapIso (imageCompCokernelMonoIso a b) ≪≫
          imageCompCokernelTargetIso F a b ≪≫
          (imageCompCokernelMonoIso (F.map a) (F.map b)).symm).hom =
        F.map (cokernel.π a ≫ (imageCompCokernelMonoIso a b).hom) ≫
          (imageCompCokernelTargetIso F a b).hom ≫
          (imageCompCokernelMonoIso (F.map a) (F.map b)).inv := by
            simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
              Functor.map_comp, Category.assoc]
    _ = F.map (factorThruImage b ≫ cokernel.π (imageCompMap a b)) ≫
          (imageCompCokernelTargetIso F a b).hom ≫
          (imageCompCokernelMonoIso (F.map a) (F.map b)).inv := by
            rw [imageCompCokernelMonoIso_π]
    _ = factorThruImage (F.map b) ≫
          cokernel.π (imageCompMap (F.map a) (F.map b)) ≫
          (imageCompCokernelMonoIso (F.map a) (F.map b)).inv := by
            simpa only [Category.assoc] using congrArg
              (fun f => f ≫ (imageCompCokernelMonoIso (F.map a) (F.map b)).inv)
              (imageCompCokernelTargetIso_projection F a b)
    _ = cokernel.π (F.map a) :=
      imageCompCokernelMonoIso_inverse_projection (F.map a) (F.map b)
    _ = F.map (cokernel.π a) ≫ (PreservesCokernel.iso F a).hom :=
      (PreservesCokernel.π_iso_hom F a).symm

end Coefficients

end CategoryTheory
