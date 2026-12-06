/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

/-!
# Morphisms of binary fans and descent along colimit presentations

For objects `A B` of an arbitrary category, `BinaryFan.homMk h h₁ h₂ : c ⟶ c'` is the morphism of
binary fans `c c' : BinaryFan A B` with underlying morphism `h : c.pt ⟶ c'.pt`, given
`h ≫ c'.fst = c.fst` and `h ≫ c'.snd = c.snd`. Applied to the fan
`(Cone.postcompose (mapPair f f)).obj D`, whose projections are `D.fst ≫ f` and `D.snd ≫ f`, it
builds maps of fans over a morphism `f : X ⟶ Y` of bases.

Let `P` be a colimit presentation of `X` and let `source target : E ⟶ P.diag` be natural
transformations from a diagram `E` with a colimit.

* `BinaryFan.ofColimitPresentation P E source target : BinaryFan X X` has point `colimit E` and
  projections `colimit.desc E (Cocone.mk X (source ≫ P.ι))` and
  `colimit.desc E (Cocone.mk X (target ≫ P.ι))`.
* A natural transformation `α : E ⟶ F` with `α ≫ sourceF = sourceE` and `α ≫ targetF = targetE`
  descends to the morphism of fans `ofColimitPresentationHom P α hs ht` with underlying morphism
  `colimMap α`; this is functorial in `α`.
* A natural transformation `diagonal : P.diag ⟶ E` with `diagonal ≫ source = 𝟙 P.diag` and
  `diagonal ≫ target = 𝟙 P.diag` descends to the morphism `X ⟶ colimit E` induced by the cocone
  `diagonal ≫ (colimit.cocone E).ι`, which is a section of both projections; it is a morphism of
  fans from `BinaryFan.mk (𝟙 X) (𝟙 X)` (`ofColimitPresentationReflexive`).
-/

@[expose] public section

namespace CategoryTheory.Limits.BinaryFan

universe w t v u

variable {C : Type u} [Category.{v} C]

/-- For binary fans `c c' : BinaryFan A B` and `h : c.pt ⟶ c'.pt` with `h ≫ c'.fst = c.fst` and
`h ≫ c'.snd = c.snd`, the morphism of fans `c ⟶ c'` with underlying morphism `h`. -/
@[simps]
def homMk {A B : C} {c c' : BinaryFan A B} (h : c.pt ⟶ c'.pt) (h₁ : h ≫ c'.fst = c.fst)
    (h₂ : h ≫ c'.snd = c.snd) : c ⟶ c' where
  hom := h
  w j := by rcases j with ⟨⟨⟩⟩ <;> assumption

section ColimitPresentation

variable {X : C} {J : Type w} [Category.{t} J] (P : ColimitPresentation J X)

/-- For a colimit presentation `P` of `X`, a diagram `E : J ⥤ C` with a colimit and natural
transformations `source target : E ⟶ P.diag`, the binary fan
`BinaryFan.mk (colimit.desc E (Cocone.mk X (source ≫ P.ι)))
(colimit.desc E (Cocone.mk X (target ≫ P.ι)))` with point `colimit E`. -/
noncomputable abbrev ofColimitPresentation (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) : BinaryFan X X :=
  BinaryFan.mk (colimit.desc E (Cocone.mk X (source ≫ P.ι)))
    (colimit.desc E (Cocone.mk X (target ≫ P.ι)))

/-- On each colimit injection, the first projection of `ofColimitPresentation P E source target`
is `source.app j ≫ P.ι.app j`. -/
@[reassoc (attr := simp)]
theorem ι_ofColimitPresentation_fst (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag)
    (j : J) :
    colimit.ι E j ≫ (ofColimitPresentation P E source target).fst =
      source.app j ≫ P.ι.app j :=
  colimit.ι_desc (Cocone.mk X (source ≫ P.ι)) j

/-- On each colimit injection, the second projection of `ofColimitPresentation P E source target`
is `target.app j ≫ P.ι.app j`. -/
@[reassoc (attr := simp)]
theorem ι_ofColimitPresentation_snd (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag)
    (j : J) :
    colimit.ι E j ≫ (ofColimitPresentation P E source target).snd =
      target.app j ≫ P.ι.app j :=
  colimit.ι_desc (Cocone.mk X (target ≫ P.ι)) j

/-- For diagrams `E F : J ⥤ C` with colimits, `sourceE targetE : E ⟶ P.diag`,
`sourceF targetF : F ⟶ P.diag` and `α : E ⟶ F` with `α ≫ sourceF = sourceE` and
`α ≫ targetF = targetE`, the morphism of fans
`ofColimitPresentation P E sourceE targetE ⟶ ofColimitPresentation P F sourceF targetF` with
underlying morphism `colimMap α`. -/
noncomputable def ofColimitPresentationHom {E F : J ⥤ C} [HasColimit E] [HasColimit F]
    {sourceE targetE : E ⟶ P.diag} {sourceF targetF : F ⟶ P.diag} (α : E ⟶ F)
    (hs : α ≫ sourceF = sourceE) (ht : α ≫ targetF = targetE) :
    ofColimitPresentation P E sourceE targetE ⟶ ofColimitPresentation P F sourceF targetF :=
  homMk (colimMap α) (colimit.hom_ext fun j => by simp [← hs])
    (colimit.hom_ext fun j => by simp [← ht])

/-- The underlying morphism of `ofColimitPresentationHom P α hs ht` is `colimMap α`. -/
@[simp]
theorem ofColimitPresentationHom_hom {E F : J ⥤ C} [HasColimit E] [HasColimit F]
    {sourceE targetE : E ⟶ P.diag} {sourceF targetF : F ⟶ P.diag} (α : E ⟶ F)
    (hs : α ≫ sourceF = sourceE) (ht : α ≫ targetF = targetE) :
    (ofColimitPresentationHom P α hs ht).hom = colimMap α :=
  rfl

/-- The descended morphism of `𝟙 E` is the identity of `ofColimitPresentation P E source target`. -/
@[simp]
theorem ofColimitPresentationHom_id (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) :
    ofColimitPresentationHom P (𝟙 E) (Category.id_comp source) (Category.id_comp target) =
      𝟙 (ofColimitPresentation P E source target) := by
  ext : 1
  exact colimit.hom_ext fun j => by simp

/-- Descended morphisms compose: for `α : E ⟶ F` and `β : F ⟶ G` compatible with the anchors,
the descended morphism of `α ≫ β` is the composite of the descended morphisms. -/
theorem ofColimitPresentationHom_comp {E F G : J ⥤ C} [HasColimit E] [HasColimit F]
    [HasColimit G] {sourceE targetE : E ⟶ P.diag} {sourceF targetF : F ⟶ P.diag}
    {sourceG targetG : G ⟶ P.diag} (α : E ⟶ F) (β : F ⟶ G)
    (hsα : α ≫ sourceF = sourceE) (htα : α ≫ targetF = targetE)
    (hsβ : β ≫ sourceG = sourceF) (htβ : β ≫ targetG = targetF) :
    ofColimitPresentationHom P (α ≫ β) (by rw [Category.assoc, hsβ, hsα])
        (by rw [Category.assoc, htβ, htα]) =
      ofColimitPresentationHom P α hsα htα ≫ ofColimitPresentationHom P β hsβ htβ := by
  ext : 1
  exact colimit.hom_ext fun j => by simp

/-- For a colimit presentation `P` of `X` and `diagonal : P.diag ⟶ E` into a diagram with a
colimit, the morphism `X ⟶ colimit E` induced by the cocone `diagonal ≫ (colimit.cocone E).ι`
and the colimit `P.isColimit`. -/
noncomputable def ofColimitPresentationDiagonal (E : J ⥤ C) [HasColimit E]
    (diagonal : P.diag ⟶ E) : X ⟶ colimit E :=
  P.isColimit.desc (Cocone.mk (colimit E) (diagonal ≫ (colimit.cocone E).ι))

/-- On each leg of the presentation, the descended diagonal is
`P.ι.app j ≫ ofColimitPresentationDiagonal P E diagonal = diagonal.app j ≫ colimit.ι E j`. -/
@[reassoc (attr := simp)]
theorem ι_ofColimitPresentationDiagonal (E : J ⥤ C) [HasColimit E] (diagonal : P.diag ⟶ E)
    (j : J) :
    P.ι.app j ≫ ofColimitPresentationDiagonal P E diagonal = diagonal.app j ≫ colimit.ι E j :=
  P.isColimit.fac (Cocone.mk (colimit E) (diagonal ≫ (colimit.cocone E).ι)) j

/-- If `diagonal ≫ source = 𝟙 P.diag`, the descended diagonal is a section of the first
projection: `ofColimitPresentationDiagonal P E diagonal ≫
(ofColimitPresentation P E source target).fst = 𝟙 X`. -/
@[reassoc (attr := simp)]
theorem ofColimitPresentationDiagonal_fst (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E) (hs : diagonal ≫ source = 𝟙 P.diag) :
    ofColimitPresentationDiagonal P E diagonal ≫ (ofColimitPresentation P E source target).fst =
      𝟙 X :=
  P.isColimit.hom_ext fun j => by
    have hj : diagonal.app j ≫ source.app j = 𝟙 (P.diag.obj j) := by
      rw [← NatTrans.comp_app, hs, NatTrans.id_app]
    simp [reassoc_of% hj]

/-- If `diagonal ≫ target = 𝟙 P.diag`, the descended diagonal is a section of the second
projection: `ofColimitPresentationDiagonal P E diagonal ≫
(ofColimitPresentation P E source target).snd = 𝟙 X`. -/
@[reassoc (attr := simp)]
theorem ofColimitPresentationDiagonal_snd (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E) (ht : diagonal ≫ target = 𝟙 P.diag) :
    ofColimitPresentationDiagonal P E diagonal ≫ (ofColimitPresentation P E source target).snd =
      𝟙 X :=
  P.isColimit.hom_ext fun j => by
    have hj : diagonal.app j ≫ target.app j = 𝟙 (P.diag.obj j) := by
      rw [← NatTrans.comp_app, ht, NatTrans.id_app]
    simp [reassoc_of% hj]

/-- For anchors `source target : E ⟶ P.diag` and `diagonal : P.diag ⟶ E` with
`diagonal ≫ source = 𝟙 P.diag` and `diagonal ≫ target = 𝟙 P.diag`, the morphism of fans
`BinaryFan.mk (𝟙 X) (𝟙 X) ⟶ ofColimitPresentation P E source target` with underlying morphism
`ofColimitPresentationDiagonal P E diagonal`. -/
noncomputable def ofColimitPresentationReflexive (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) :
    BinaryFan.mk (𝟙 X) (𝟙 X) ⟶ ofColimitPresentation P E source target :=
  homMk (ofColimitPresentationDiagonal P E diagonal)
    (ofColimitPresentationDiagonal_fst P E source target diagonal hs)
    (ofColimitPresentationDiagonal_snd P E source target diagonal ht)

/-- The underlying morphism of `ofColimitPresentationReflexive` is
`ofColimitPresentationDiagonal P E diagonal`. -/
@[simp]
theorem ofColimitPresentationReflexive_hom (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) :
    (ofColimitPresentationReflexive P E source target diagonal hs ht).hom =
      ofColimitPresentationDiagonal P E diagonal :=
  rfl

end ColimitPresentation

end CategoryTheory.Limits.BinaryFan
