/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.ComponentCubical

/-!
# Ordinary imports of swapped component cubical data

The original composition order and strict axes are retained. Variable swap inverts
the entire tensorator Iso, exchanging its hom and inverse, and supplies all five laws.
-/

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.GrayCategoryStruct CategoryTheory.GrayCategoryOps

universe u v w x

variable {B : Type u} [GrayCategory.{x, w, v} B]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

example (a b c : B) :
    Gray.CubicalData (a ⟶ b) (b ⟶ c) (a ⟶ c) (fun p q => p ≫ q) :=
  Gray.Component.data a b c

example (a b c : B) : Gray.IsCubical (Gray.Component.data a b c) :=
  Gray.Component.data_cubical a b c

example {a b c : B} {p p' : a ⟶ b} (eta : p ⟶ p') (q : b ⟶ c) :
    ((Gray.Component.data a b c).left q).map eta = eta ▷ₖ q := rfl

example {a b c : B} (p : a ⟶ b) {q q' : b ⟶ c} (theta : q ⟶ q') :
    ((Gray.Component.data a b c).right p).map theta = p ◁ₖ theta := rfl

example {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    (Gray.Component.data a b c).γ eta theta =
      (GrayCategory.tensorator eta theta).symm := rfl

example {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((Gray.Component.data a b c).γ eta theta).hom =
      (GrayCategory.tensorator eta theta).inv := rfl

example {a b c : B} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((Gray.Component.data a b c).γ eta theta).inv =
      (GrayCategory.tensorator eta theta).hom := rfl
