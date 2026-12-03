/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Presentation

/-!
# Objects with two anchors to a base

For an object `X` of an arbitrary category `C`, a `RelativeWalkingSpan X` is an object `carrier`
with two morphisms `source target : carrier ⟶ X`.

* `RelativeWalkingSpan X` is a category: a morphism `D ⟶ E` is a morphism of carriers `f` with
  `f ≫ E.source = D.source` and `f ≫ E.target = D.target`, composed as morphisms of `C`.
  `RelativeWalkingSpan.isoMk` builds isomorphisms from carrier isomorphisms.
* A functor `F : C ⥤ C'` sends spans over `X` to spans over `F.obj X`
  (`RelativeWalkingSpan.mapFunctor F`).
* `RelativeWalkingSpan.Map D E f` is a map of carriers over a morphism `f : X ⟶ Y` of bases;
  such maps have identities, composites and functorial images.
* `RelativeWalkingSpan.Reflexive D` is a diagonal section `X ⟶ D.carrier` of both anchors;
  these are the morphisms `refl X ⟶ D` from the span with both anchors `𝟙 X`
  (`reflexiveEquivHom`). `Map.PreservesReflexive` says that a map over `f` carries one chosen
  diagonal to the other.
* Given a colimit presentation `P` of `X` and natural transformations `source target : E ⟶ P.diag`
  from a diagram `E` with a colimit, `RelativeWalkingSpan.ofColimitPresentation P E source target`
  has carrier `colimit E` and the anchors induced on the colimit. Natural maps of such data
  descend to morphisms, functorially, and natural diagonal sections descend to `Reflexive`
  structures through the induced morphism `X ⟶ colimit E`.

No limits or geometric structure are assumed.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w t v u v' u' v'' u''

variable {C : Type u} [Category.{v} C]

/-- For `X : C`, an object `carrier` of `C` with two morphisms `source target : carrier ⟶ X`. -/
structure RelativeWalkingSpan (X : C) where
  /-- The object carrying the two anchors. -/
  carrier : C
  /-- The first anchor `carrier ⟶ X`. -/
  source : carrier ⟶ X
  /-- The second anchor `carrier ⟶ X`. -/
  target : carrier ⟶ X

namespace RelativeWalkingSpan

variable {X : C}

/-- For `D E : RelativeWalkingSpan X`, a morphism `carrierMap : D.carrier ⟶ E.carrier` with
`carrierMap ≫ E.source = D.source` and `carrierMap ≫ E.target = D.target`. -/
@[ext]
structure Hom (D E : RelativeWalkingSpan X) where
  /-- The morphism of carriers. -/
  carrierMap : D.carrier ⟶ E.carrier
  source_comm : carrierMap ≫ E.source = D.source := by cat_disch
  target_comm : carrierMap ≫ E.target = D.target := by cat_disch

attribute [reassoc (attr := simp)] Hom.source_comm Hom.target_comm

/-- Spans over `X` form a category: morphisms are `RelativeWalkingSpan.Hom`, with identity
`𝟙 D.carrier` and composite `f.carrierMap ≫ g.carrierMap` on carriers. -/
instance : Category (RelativeWalkingSpan X) where
  Hom := Hom
  id D := { carrierMap := 𝟙 D.carrier }
  comp f g := { carrierMap := f.carrierMap ≫ g.carrierMap }

/-- Morphisms of spans over `X` are equal when their carrier maps are equal. -/
@[ext]
theorem hom_ext {D E : RelativeWalkingSpan X} {f g : D ⟶ E}
    (h : f.carrierMap = g.carrierMap) : f = g :=
  Hom.ext h

/-- The carrier map of `𝟙 D` is `𝟙 D.carrier`. -/
@[simp]
theorem id_carrierMap (D : RelativeWalkingSpan X) : (𝟙 D : D ⟶ D).carrierMap = 𝟙 D.carrier :=
  rfl

/-- The carrier map of `f ≫ g` is `f.carrierMap ≫ g.carrierMap`. -/
@[simp, reassoc]
theorem comp_carrierMap {D E F : RelativeWalkingSpan X} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).carrierMap = f.carrierMap ≫ g.carrierMap :=
  rfl

/-- The isomorphism `D ≅ E` of spans over `X` given by an isomorphism of carriers
`e : D.carrier ≅ E.carrier` with `e.hom ≫ E.source = D.source` and
`e.hom ≫ E.target = D.target`; its inverse has carrier map `e.inv`. -/
@[simps]
def isoMk {D E : RelativeWalkingSpan X} (e : D.carrier ≅ E.carrier)
    (hs : e.hom ≫ E.source = D.source) (ht : e.hom ≫ E.target = D.target) : D ≅ E where
  hom := { carrierMap := e.hom }
  inv :=
    { carrierMap := e.inv
      source_comm := by rw [Iso.inv_comp_eq, hs]
      target_comm := by rw [Iso.inv_comp_eq, ht] }

section Functor

variable {C' : Type u'} [Category.{v'} C']

/-- The image of `D : RelativeWalkingSpan X` under `F : C ⥤ C'`: carrier `F.obj D.carrier` with
anchors `F.map D.source` and `F.map D.target`. -/
@[simps]
def map (D : RelativeWalkingSpan X) (F : C ⥤ C') : RelativeWalkingSpan (F.obj X) where
  carrier := F.obj D.carrier
  source := F.map D.source
  target := F.map D.target

/-- The functor `RelativeWalkingSpan X ⥤ RelativeWalkingSpan (F.obj X)` induced by `F : C ⥤ C'`,
sending `D` to `D.map F` and a morphism `f` to the morphism with carrier map
`F.map f.carrierMap`. -/
@[simps]
def mapFunctor (F : C ⥤ C') : RelativeWalkingSpan X ⥤ RelativeWalkingSpan (F.obj X) where
  obj D := D.map F
  map {D E} f :=
    { carrierMap := F.map f.carrierMap
      source_comm := by
        change F.map f.carrierMap ≫ F.map E.source = F.map D.source
        rw [← F.map_comp, f.source_comm]
      target_comm := by
        change F.map f.carrierMap ≫ F.map E.target = F.map D.target
        rw [← F.map_comp, f.target_comm] }
  map_id D := by
    ext
    exact F.map_id D.carrier
  map_comp f g := by
    ext
    exact F.map_comp f.carrierMap g.carrierMap

end Functor

/-! ## Maps over a base morphism -/

section Map

variable {Y Z : C}

/-- For `D : RelativeWalkingSpan X`, `E : RelativeWalkingSpan Y` and `baseMap : X ⟶ Y`, a morphism
`carrierMap : D.carrier ⟶ E.carrier` with `carrierMap ≫ E.source = D.source ≫ baseMap` and
`carrierMap ≫ E.target = D.target ≫ baseMap`. -/
@[ext]
structure Map (D : RelativeWalkingSpan X) (E : RelativeWalkingSpan Y) (baseMap : X ⟶ Y) where
  /-- The morphism of carriers. -/
  carrierMap : D.carrier ⟶ E.carrier
  source_comm : carrierMap ≫ E.source = D.source ≫ baseMap
  target_comm : carrierMap ≫ E.target = D.target ≫ baseMap

attribute [reassoc] Map.source_comm Map.target_comm

namespace Map

/-- The identity map `D.Map D (𝟙 X)`, with carrier map `𝟙 D.carrier`. -/
@[simps]
def id (D : RelativeWalkingSpan X) : D.Map D (𝟙 X) where
  carrierMap := 𝟙 D.carrier
  source_comm := by simp
  target_comm := by simp

/-- For `a : D.Map E f` and `b : E.Map F g`, the composite `D.Map F (f ≫ g)` with carrier map
`a.carrierMap ≫ b.carrierMap`. -/
@[simps]
def comp {D : RelativeWalkingSpan X} {E : RelativeWalkingSpan Y} {F : RelativeWalkingSpan Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (a : D.Map E f) (b : E.Map F g) : D.Map F (f ≫ g) where
  carrierMap := a.carrierMap ≫ b.carrierMap
  source_comm := by rw [Category.assoc, b.source_comm, a.source_comm_assoc]
  target_comm := by rw [Category.assoc, b.target_comm, a.target_comm_assoc]

/-- For `f : D ⟶ E` in `RelativeWalkingSpan X`, the map `D.Map E (𝟙 X)` with carrier map
`f.carrierMap`. -/
@[simps]
def ofHom {D E : RelativeWalkingSpan X} (f : D ⟶ E) : D.Map E (𝟙 X) where
  carrierMap := f.carrierMap
  source_comm := by simp
  target_comm := by simp

/-- For `a : D.Map E f` and `F : C ⥤ C'`, the map `(D.map F).Map (E.map F) (F.map f)` with
carrier map `F.map a.carrierMap`. -/
@[simps]
def map {C' : Type u'} [Category.{v'} C'] {D : RelativeWalkingSpan X} {E : RelativeWalkingSpan Y}
    {f : X ⟶ Y} (a : D.Map E f) (F : C ⥤ C') : (D.map F).Map (E.map F) (F.map f) where
  carrierMap := F.map a.carrierMap
  source_comm := by
    change F.map a.carrierMap ≫ F.map E.source = F.map D.source ≫ F.map f
    rw [← F.map_comp, a.source_comm, F.map_comp]
  target_comm := by
    change F.map a.carrierMap ≫ F.map E.target = F.map D.target ≫ F.map f
    rw [← F.map_comp, a.target_comm, F.map_comp]

end Map

end Map

/-! ## Reflexive spans -/

/-- A diagonal section of `D : RelativeWalkingSpan X`: a morphism `diagonal : X ⟶ D.carrier`
with `diagonal ≫ D.source = 𝟙 X` and `diagonal ≫ D.target = 𝟙 X`. -/
structure Reflexive (D : RelativeWalkingSpan X) where
  /-- The diagonal section. -/
  diagonal : X ⟶ D.carrier
  diagonal_source : diagonal ≫ D.source = 𝟙 X
  diagonal_target : diagonal ≫ D.target = 𝟙 X

attribute [reassoc (attr := simp)] Reflexive.diagonal_source Reflexive.diagonal_target

/-- For a diagonal section `r` of `D` and `F : C ⥤ C'`, the diagonal section `F.map r.diagonal`
of `D.map F`. -/
@[simps]
def Reflexive.map {C' : Type u'} [Category.{v'} C'] {D : RelativeWalkingSpan X}
    (r : D.Reflexive) (F : C ⥤ C') : (D.map F).Reflexive where
  diagonal := F.map r.diagonal
  diagonal_source := by
    change F.map r.diagonal ≫ F.map D.source = 𝟙 (F.obj X)
    rw [← F.map_comp, r.diagonal_source, F.map_id]
  diagonal_target := by
    change F.map r.diagonal ≫ F.map D.target = 𝟙 (F.obj X)
    rw [← F.map_comp, r.diagonal_target, F.map_id]

/-- The span `X ← X → X` whose carrier is `X` and whose anchors are both `𝟙 X`. -/
abbrev refl (X : C) : RelativeWalkingSpan X where
  carrier := X
  source := 𝟙 X
  target := 𝟙 X

/-- Diagonal sections of `D` are the morphisms `refl X ⟶ D`: a section `r` corresponds to the
morphism with carrier map `r.diagonal`, and a morphism `f` to the section `f.carrierMap`. -/
@[simps]
def reflexiveEquivHom (D : RelativeWalkingSpan X) : D.Reflexive ≃ (refl X ⟶ D) where
  toFun r :=
    { carrierMap := r.diagonal
      source_comm := r.diagonal_source
      target_comm := r.diagonal_target }
  invFun f :=
    { diagonal := f.carrierMap
      diagonal_source := f.source_comm
      diagonal_target := f.target_comm }
  left_inv _ := rfl
  right_inv _ := rfl

section PreservesReflexive

variable {Y Z : C}

/-- For `a : D.Map E f` and diagonal sections `rD` of `D` and `rE` of `E`, the proposition
`rD.diagonal ≫ a.carrierMap = f ≫ rE.diagonal`. -/
def Map.PreservesReflexive {D : RelativeWalkingSpan X} {E : RelativeWalkingSpan Y} {f : X ⟶ Y}
    (a : D.Map E f) (rD : D.Reflexive) (rE : E.Reflexive) : Prop :=
  rD.diagonal ≫ a.carrierMap = f ≫ rE.diagonal

/-- The identity map `Map.id D` preserves every diagonal section `rD` of `D`. -/
theorem Map.PreservesReflexive.id {D : RelativeWalkingSpan X} (rD : D.Reflexive) :
    (Map.id D).PreservesReflexive rD rD := by
  simp [Map.PreservesReflexive]

/-- If `a : D.Map E f` carries `rD` to `rE` and `b : E.Map F g` carries `rE` to `rF`, then
`a.comp b : D.Map F (f ≫ g)` carries `rD` to `rF`. -/
theorem Map.PreservesReflexive.comp {D : RelativeWalkingSpan X} {E : RelativeWalkingSpan Y}
    {F : RelativeWalkingSpan Z} {f : X ⟶ Y} {g : Y ⟶ Z} {a : D.Map E f} {b : E.Map F g}
    {rD : D.Reflexive} {rE : E.Reflexive} {rF : F.Reflexive}
    (ha : a.PreservesReflexive rD rE) (hb : b.PreservesReflexive rE rF) :
    (a.comp b).PreservesReflexive rD rF := by
  unfold Map.PreservesReflexive at ha hb ⊢
  rw [Map.comp_carrierMap, ← Category.assoc, ha, Category.assoc, hb, Category.assoc]

/-- If `a : D.Map E f` carries `rD` to `rE`, then for `F : C ⥤ C'` the image
`a.map F : (D.map F).Map (E.map F) (F.map f)` carries `rD.map F` to `rE.map F`. -/
theorem Map.PreservesReflexive.map {C' : Type u'} [Category.{v'} C'] {D : RelativeWalkingSpan X}
    {E : RelativeWalkingSpan Y} {f : X ⟶ Y} {a : D.Map E f} {rD : D.Reflexive}
    {rE : E.Reflexive} (ha : a.PreservesReflexive rD rE) (F : C ⥤ C') :
    (a.map F).PreservesReflexive (rD.map F) (rE.map F) := by
  unfold Map.PreservesReflexive at ha ⊢
  change F.map rD.diagonal ≫ F.map a.carrierMap = F.map f ≫ F.map rE.diagonal
  rw [← F.map_comp, ha, F.map_comp]

/-- For `f : D ⟶ E` in `RelativeWalkingSpan X`, the map `Map.ofHom f` carries `rD` to `rE` if
and only if `reflexiveEquivHom D rD ≫ f = reflexiveEquivHom E rE`, that is,
`rD.diagonal ≫ f.carrierMap = rE.diagonal`. -/
theorem Map.preservesReflexive_ofHom_iff {D E : RelativeWalkingSpan X} (f : D ⟶ E)
    (rD : D.Reflexive) (rE : E.Reflexive) :
    (Map.ofHom f).PreservesReflexive rD rE ↔
      reflexiveEquivHom D rD ≫ f = reflexiveEquivHom E rE := by
  rw [Map.PreservesReflexive, Map.ofHom_carrierMap, Category.id_comp]
  constructor
  · intro h
    ext
    exact h
  · intro h
    exact congrArg Hom.carrierMap h

end PreservesReflexive

/-! ## Descent along colimit presentations -/

section ColimitPresentation

variable {J : Type w} [Category.{t} J] (P : ColimitPresentation J X)

/-- For a colimit presentation `P` of `X`, a diagram `E : J ⥤ C` with a colimit and natural
transformations `source target : E ⟶ P.diag`, the span over `X` with carrier `colimit E` and
anchors `colimit.desc E (Cocone.mk X (source ≫ P.ι))` and
`colimit.desc E (Cocone.mk X (target ≫ P.ι))`. -/
noncomputable abbrev ofColimitPresentation (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) : RelativeWalkingSpan X where
  carrier := colimit E
  source := colimit.desc E (Cocone.mk X (source ≫ P.ι))
  target := colimit.desc E (Cocone.mk X (target ≫ P.ι))

/-- On each colimit injection, the first anchor of `ofColimitPresentation P E source target` is
`source.app j ≫ P.ι.app j`. -/
@[reassoc (attr := simp)]
theorem ι_ofColimitPresentation_source (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag)
    (j : J) :
    colimit.ι E j ≫ (ofColimitPresentation P E source target).source =
      source.app j ≫ P.ι.app j :=
  colimit.ι_desc (Cocone.mk X (source ≫ P.ι)) j

/-- On each colimit injection, the second anchor of `ofColimitPresentation P E source target` is
`target.app j ≫ P.ι.app j`. -/
@[reassoc (attr := simp)]
theorem ι_ofColimitPresentation_target (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag)
    (j : J) :
    colimit.ι E j ≫ (ofColimitPresentation P E source target).target =
      target.app j ≫ P.ι.app j :=
  colimit.ι_desc (Cocone.mk X (target ≫ P.ι)) j

/-- For diagrams `E F : J ⥤ C` with colimits, anchors `sourceE targetE : E ⟶ P.diag` and
`sourceF targetF : F ⟶ P.diag`, and `α : E ⟶ F` with `α ≫ sourceF = sourceE` and
`α ≫ targetF = targetE`, the morphism of descended spans with carrier map `colimMap α`. -/
noncomputable def ofColimitPresentationHom {E F : J ⥤ C} [HasColimit E] [HasColimit F]
    {sourceE targetE : E ⟶ P.diag} {sourceF targetF : F ⟶ P.diag} (α : E ⟶ F)
    (hs : α ≫ sourceF = sourceE) (ht : α ≫ targetF = targetE) :
    ofColimitPresentation P E sourceE targetE ⟶ ofColimitPresentation P F sourceF targetF where
  carrierMap := colimMap α
  source_comm := colimit.hom_ext fun j => by
    simp [← hs]
  target_comm := colimit.hom_ext fun j => by
    simp [← ht]

/-- The carrier map of `ofColimitPresentationHom P α hs ht` is `colimMap α`. -/
@[simp]
theorem ofColimitPresentationHom_carrierMap {E F : J ⥤ C} [HasColimit E] [HasColimit F]
    {sourceE targetE : E ⟶ P.diag} {sourceF targetF : F ⟶ P.diag} (α : E ⟶ F)
    (hs : α ≫ sourceF = sourceE) (ht : α ≫ targetF = targetE) :
    (ofColimitPresentationHom P α hs ht).carrierMap = colimMap α :=
  rfl

/-- The descended morphism of `𝟙 E` is the identity of `ofColimitPresentation P E source target`. -/
@[simp]
theorem ofColimitPresentationHom_id (E : J ⥤ C) [HasColimit E] (source target : E ⟶ P.diag) :
    ofColimitPresentationHom P (𝟙 E) (Category.id_comp source) (Category.id_comp target) =
      𝟙 (ofColimitPresentation P E source target) := by
  ext j
  simp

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
  ext j
  simp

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

/-- For anchors `source target : E ⟶ P.diag` and `diagonal : P.diag ⟶ E` with
`diagonal ≫ source = 𝟙 P.diag` and `diagonal ≫ target = 𝟙 P.diag`, the diagonal section
`ofColimitPresentationDiagonal P E diagonal` of `ofColimitPresentation P E source target`. -/
@[simps]
noncomputable def ofColimitPresentationReflexive (E : J ⥤ C) [HasColimit E]
    (source target : E ⟶ P.diag) (diagonal : P.diag ⟶ E)
    (hs : diagonal ≫ source = 𝟙 P.diag) (ht : diagonal ≫ target = 𝟙 P.diag) :
    (ofColimitPresentation P E source target).Reflexive where
  diagonal := ofColimitPresentationDiagonal P E diagonal
  diagonal_source := P.isColimit.hom_ext fun j => by
    have hj : diagonal.app j ≫ source.app j = 𝟙 (P.diag.obj j) := by
      rw [← NatTrans.comp_app, hs, NatTrans.id_app]
    simp [reassoc_of% hj]
  diagonal_target := P.isColimit.hom_ext fun j => by
    have hj : diagonal.app j ≫ target.app j = 𝟙 (P.diag.obj j) := by
      rw [← NatTrans.comp_app, ht, NatTrans.id_app]
    simp [reassoc_of% hj]

end ColimitPresentation

end RelativeWalkingSpan

end CategoryTheory
