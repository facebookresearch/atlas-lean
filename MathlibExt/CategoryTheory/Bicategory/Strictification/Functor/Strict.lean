/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Functor.Horizontal
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strictification of a pseudofunctor

An arbitrary weak pseudofunctor maps each arrow of a string. Its two-cell
action is conjugated by the recursively chosen mapped evaluation comparison,
so it keeps the original weak unit and compositor. The resulting map of
string bicategories is an actual strict pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe wB vB uB wC vC uC

variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
  {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- The full strict-functor core with both derived whisker laws. -/
def strictificationPreCore (F : B ⥤ᵖ C) :
    @StrictPseudofunctorPreCore (Paths B) (@stringBicategory B instB)
      (Paths C) (@stringBicategory C instC) := by
  let homFunctors (a b : Paths B) := mappedHomFunctor F (a : B) (b : B)
  let leftProofs (a b c : B)
      (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :=
    mappedHomFunctor_whisker_left F p η
  let rightProofs (a b c : B)
      {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :=
    mappedHomFunctor_whisker_right F η q
  letI instSB : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
  letI instSC : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
  let P : @PrelaxFunctor (Paths B) instSB (Paths C) instSC :=
    PrelaxFunctor.mkOfHomFunctors (fun a : Paths B => (F.obj (a : B) : Paths C))
      homFunctors
  exact {
    toPrelaxFunctor := P
    map_id a := rfl
    map_comp p q := F.toPrefunctor.mapPath_comp p q
    map₂_whisker_left {a b c} p {q q'} η :=
      leftProofs (a : B) (b : B) (c : B) p η
    map₂_whisker_right {a b c} {p p'} η q :=
      rightProofs (a : B) (b : B) (c : B) η q
  }

/-- The strictification of every weak pseudofunctor, at independent source
and target object, arrow and cell universes. -/
def strictifyPseudofunctor (F : B ⥤ᵖ C) :
    @StrictPseudofunctor (Paths B) (@stringBicategory B instB)
      (Paths C) (@stringBicategory C instC) := by
  letI instSB : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
  letI instSC : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
  letI : @Bicategory.Strict (Paths B) instSB := @stringStrict B instB
  letI : @Bicategory.Strict (Paths C) instSC := @stringStrict C instC
  exact StrictPseudofunctor.mk'' (strictificationPreCore F)

/-- The object map is exactly the original object map. -/
@[simp] theorem strictifyPseudofunctor_obj (F : B ⥤ᵖ C) (a : B) :
    (strictifyPseudofunctor F).obj (a : Paths B) = (F.obj a : Paths C) := rfl

/-- The arrow map applies the original arrow map to every entry. -/
@[simp] theorem strictifyPseudofunctor_map (F : B ⥤ᵖ C) {a b : B}
    (p : HomCategory a b) :
    (strictifyPseudofunctor F).map p = F.toPrefunctor.mapPath p := rfl

/-- The complete original two-cell action, including both chosen comparisons. -/
@[simp] theorem strictifyPseudofunctor_map₂ (F : B ⥤ᵖ C) {a b : B}
    {p q : HomCategory a b} (η : p ⟶ q) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (@evaluationFunctor C instC (F.obj a) (F.obj b)).map
      ((strictifyPseudofunctor F).map₂
        (a := (a : Paths B)) (b := (b : Paths B)) η) =
      (mappedPathEvaluationIso F p).hom ≫ F.map₂ η.hom ≫
        (mappedPathEvaluationIso F q).inv := rfl

/-- Each hom functor is the specified conjugated map, as a whole functor. -/
@[simp] theorem strictifyPseudofunctor_mapFunctor (F : B ⥤ᵖ C) (a b : B) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapFunctor (a : Paths B) (b : Paths B) =
      mappedHomFunctor F a b := rfl

/-- The chosen unit is the equality isomorphism of the actual empty word. -/
@[simp] theorem strictifyPseudofunctor_mapId (F : B ⥤ᵖ C) (a : B) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapId (a : Paths B) =
      eqToIso (C := HomCategory (F.obj a) (F.obj a))
        (F.toPrefunctor.mapPath_nil a) := rfl

/-- The chosen compositor is the actual path-map concatenation equality. -/
@[simp] theorem strictifyPseudofunctor_mapComp (F : B ⥤ᵖ C) {a b c : B}
    (p : HomCategory a b) (q : HomCategory b c) :
    letI : Bicategory.{wB, max uB vB} (Paths B) := @stringBicategory B instB
    letI : Bicategory.{wC, max uC vC} (Paths C) := @stringBicategory C instC
    (strictifyPseudofunctor F).mapComp p q =
      eqToIso (C := HomCategory (F.obj a) (F.obj c))
        (F.toPrefunctor.mapPath_comp p q) := rfl

end CategoryTheory.Bicategory.StrictificationHom
