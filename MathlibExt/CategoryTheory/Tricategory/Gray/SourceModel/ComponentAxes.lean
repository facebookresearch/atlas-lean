/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray
public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor

/-!
# The complete strict axes of component Gray composition

Both axes use the actual component whiskerings on 2-cells and 3-cells.
Every strict 2-functor law is the corresponding original component law.
The functors have the prescribed object maps needed by the source cubical
composition in Gurski's reversed factor order.
-/

@[expose] public section

namespace CategoryTheory.GrayCategory

open Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- Full strict left whiskering, with its original 2-cell and 3-cell actions. -/
def leftWhiskeringStrictFunctor {a b : T} (p : a ⟶ b) (c : T) :
    Gray.StrictFunctor (b ⟶ c) (a ⟶ c) (fun q => p ≫ q) where
  map theta := p ◁ₖ theta
  map₂ gamma := p ◁₃ₖ gamma
  map_id q := GrayCategoryOps.whiskerL_id₂ p q
  map_comp theta theta' := GrayCategoryOps.whiskerL_comp₂ p theta theta'
  map₂_id theta := GrayCategoryOps.whiskerL₃_id p theta
  map₂_comp gamma delta := GrayCategoryOps.whiskerL₃_comp p gamma delta
  map₂_whiskerLeft := fun {_ _ _} theta {_ _} gamma =>
    GrayCategoryOps.whiskerL₃_whiskerLeft p theta gamma
  map₂_whiskerRight := fun {_ _ _} {_ _} gamma theta =>
    GrayCategoryOps.whiskerL₃_whiskerRight p gamma theta

/-- Full strict right whiskering, with its original 2-cell and 3-cell actions. -/
def rightWhiskeringStrictFunctor (a : T) {b c : T} (q : b ⟶ c) :
    Gray.StrictFunctor (a ⟶ b) (a ⟶ c) (fun p => p ≫ q) where
  map eta := eta ▷ₖ q
  map₂ gamma := gamma ▷₃ₖ q
  map_id p := GrayCategoryOps.whiskerR_id₂ p q
  map_comp eta eta' := GrayCategoryOps.whiskerR_comp₂ eta eta' q
  map₂_id eta := GrayCategoryOps.whiskerR₃_id eta q
  map₂_comp gamma delta := GrayCategoryOps.whiskerR₃_comp gamma delta q
  map₂_whiskerLeft := fun {_ _ _} eta {_ _} gamma =>
    GrayCategoryOps.whiskerR₃_whiskerLeft eta gamma q
  map₂_whiskerRight := fun {_ _ _} {_ _} gamma eta =>
    GrayCategoryOps.whiskerR₃_whiskerRight gamma eta q

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.leftWhiskeringStrictFunctor
#print axioms CategoryTheory.GrayCategory.rightWhiskeringStrictFunctor
