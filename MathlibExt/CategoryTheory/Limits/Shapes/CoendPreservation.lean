/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer

/-!
# Preservation of coends

A functor preserving the multispan colimit that presents a coend carries that coend to the coend
of the postcomposed bifunctor.  This file packages the resulting canonical isomorphism, its values
on coend generators, and the corresponding generator extensionality principle.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe vJ uJ vC uC vD uD

open CategoryTheory

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- Postcompose both variables of a bifunctor by `G`. -/
noncomputable abbrev coendMapBifunctor
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) : Jᵒᵖ ⥤ J ⥤ D :=
  F ⋙ (Functor.whiskeringRight J C D).obj G

/-- The image under `G` of the canonical coend cowedge. -/
noncomputable def coendMapCowedge
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F] :
    Cowedge (coendMapBifunctor G F) := by
  let c : Cowedge F := colimit.cocone (multispanIndexCoend F).multispan
  exact c.map G

/-- A colimit-preserving functor carries the canonical coend cowedge to a colimit cowedge. -/
noncomputable def coendMapCowedgeIsColimit
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F]
    [PreservesColimit (multispanIndexCoend F).multispan G] :
    IsColimit (coendMapCowedge G F) := by
  unfold coendMapCowedge
  exact Multicofork.isColimitMapOfPreserves
    (colimit.cocone (multispanIndexCoend F).multispan) G
    (colimit.isColimit (multispanIndexCoend F).multispan)

/-- The canonical comparison between the image of a coend and the coend of the postcomposed
bifunctor. -/
noncomputable def coendMapIso
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F]
    [HasCoend (coendMapBifunctor G F)]
    [PreservesColimit (multispanIndexCoend F).multispan G] :
    G.obj (coend F) ≅ coend (coendMapBifunctor G F) :=
  (coendMapCowedgeIsColimit G F).coconePointUniqueUpToIso
    (colimit.isColimit
      (multispanIndexCoend (coendMapBifunctor G F)).multispan)

/-- The forward coend-preservation comparison sends an included source generator to the
corresponding target generator. -/
@[reassoc]
theorem coendMapIso_hom_ι
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F]
    [HasCoend (coendMapBifunctor G F)]
    [PreservesColimit (multispanIndexCoend F).multispan G]
    (j : J) :
    G.map (coend.ι F j) ≫ (coendMapIso G F).hom =
      coend.ι (coendMapBifunctor G F) j := by
  exact (coendMapCowedgeIsColimit G F).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit
      (multispanIndexCoend (coendMapBifunctor G F)).multispan)
    (.right j)

/-- The inverse coend-preservation comparison sends a target generator to the image of the
corresponding source generator. -/
@[reassoc]
theorem coendMapIso_inv_ι
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F]
    [HasCoend (coendMapBifunctor G F)]
    [PreservesColimit (multispanIndexCoend F).multispan G]
    (j : J) :
    coend.ι (coendMapBifunctor G F) j ≫ (coendMapIso G F).inv =
      G.map (coend.ι F j) := by
  rw [← coendMapIso_hom_ι, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Maps out of the image of a coend are equal when they agree after every mapped coend
generator. -/
theorem coendMap_hom_ext
    (G : C ⥤ D) (F : Jᵒᵖ ⥤ J ⥤ C) [HasCoend F]
    [PreservesColimit (multispanIndexCoend F).multispan G]
    {Z : D} {f g : G.obj (coend F) ⟶ Z}
    (h : ∀ j : J, G.map (coend.ι F j) ≫ f = G.map (coend.ι F j) ≫ g) :
    f = g := by
  apply Cowedge.IsColimit.hom_ext (coendMapCowedgeIsColimit G F)
  intro j
  exact h j

end CategoryTheory.Limits

end
