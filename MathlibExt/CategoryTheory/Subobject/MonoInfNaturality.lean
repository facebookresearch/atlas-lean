/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap
public import MathlibExt.CategoryTheory.Subobject.MonoInf

/-!
# Naturality of the nonempty mono-intersection comparison

The maps on source and image intersections are actual factors of the ambient
maps. The comparison square follows by cancelling the target subobject arrow;
it is not an assumed isomorphism or a convergence condition.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
variable {X Y X' Y' : C}
variable (j : X ⟶ Y) (j' : X' ⟶ Y') [Mono j] [Mono j']
variable (a : X ⟶ X') (b : Y ⟶ Y') (h : j ≫ b = a ≫ j')
variable {ι : Sort w} [Nonempty ι]
variable (U : ι → Subobject X) (V : ι → Subobject X')
variable (ha : ∀ i, («exists» a).obj (U i) ≤ V i)

lemma monoImage_preserves (i : ι) :
    («exists» b).obj ((map j).obj (U i)) ≤ (map j').obj (V i) := by
  simpa only [exists_iso_map j, exists_iso_map j'] using
    image_square_preserves j j' a b h (U i) (V i) (ha i)

/-- The image intersection map is induced by the actual ambient square. -/
def monoImageInfMap :
    ((⨅ i, (map j).obj (U i) : Subobject Y) : C) ⟶
      ((⨅ i, (map j').obj (V i) : Subobject Y') : C) :=
  infMap b _ _ (monoImage_preserves j j' a b h U V ha)

/-- Naturality preserves the actual embedding arrows and the nonempty family hypothesis. -/
theorem monoInfImageIso_naturality :
    infMap a U V ha ≫ (monoInfImageIso j' V).hom =
      (monoInfImageIso j U).hom ≫ monoImageInfMap j j' a b h U V ha := by
  apply (cancel_mono (⨅ i, (map j').obj (V i)).arrow).1
  calc
    (infMap a U V ha ≫ (monoInfImageIso j' V).hom) ≫
        (⨅ i, (map j').obj (V i)).arrow = (⨅ i, U i).arrow ≫ a ≫ j' := by
      rw [Category.assoc, monoInfImageIso_hom_arrow, ← Category.assoc,
        infMap_arrow, Category.assoc]
    _ = (⨅ i, U i).arrow ≫ j ≫ b := by rw [h]
    _ = ((monoInfImageIso j U).hom ≫ monoImageInfMap j j' a b h U V ha) ≫
        (⨅ i, (map j').obj (V i)).arrow := by
      rw [Category.assoc]
      change (⨅ i, U i).arrow ≫ j ≫ b =
        (monoInfImageIso j U).hom ≫
          (infMap b _ _ (monoImage_preserves j j' a b h U V ha) ≫
            (⨅ i, (map j').obj (V i)).arrow)
      rw [infMap_arrow, ← Category.assoc, monoInfImageIso_hom_arrow, Category.assoc]

/-- Identity maps induce the actual identity intersection maps. -/
lemma monoImageInfMap_id (j : X ⟶ Y) [Mono j] (U : ι → Subobject X) :
    monoImageInfMap j j (𝟙 X) (𝟙 Y) (by simp) U U
      (fun i => identity_preserves (U i)) = 𝟙 _ := by
  apply (cancel_mono (⨅ i, (map j).obj (U i)).arrow).1
  rw [monoImageInfMap, infMap_arrow, Category.comp_id, Category.id_comp]

end CategoryTheory.Subobject
