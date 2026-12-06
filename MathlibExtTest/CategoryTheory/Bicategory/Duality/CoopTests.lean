/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
/-!
# `Coop` transparency and involution regression tests

Guards that `Coop B` remains definitionally transparent for objects,
1-cells, 2-cells, vertical composition, whiskerings (swapped), associator
orientation, unitors (swapped and inverted), and involution
`Coop (Coop B) = B`. Extracted from production `Duality.Coop`.
-/

namespace CategoryTheory.CoopTests

open CategoryTheory CategoryTheory.Bicategory
open Coop

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Transparency

variable {x y z : Coop B}

example : Coop B = B := rfl

example : (x ⟶ y) = CoopHom x y := rfl

example (f g : x ⟶ y) : (f ⟶ g) = (toB g ⟶ toB f) := rfl

example (f : x ⟶ y) : (𝟙 f : f ⟶ f) = 𝟙 (toB f) := rfl

example (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g : x ⟶ z) = ((toB g ≫ toB f : _) : CoopHom x z) := rfl

example {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ) = (θ ≫ η : toB h ⟶ toB f) := rfl

example (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    Bicategory.whiskerRight (B := B) η (toB f) = f ◁ η := rfl

example {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    Bicategory.whiskerLeft (B := B) (toB h) η = η ▷ h := rfl

example (f : x ⟶ y) (g : y ⟶ z) {w : Coop B} (h : z ⟶ w) :
    (α_ (toB h) (toB g) (toB f)).hom = (α_ f g h).hom := rfl

example (f : x ⟶ y) : (ρ_ (toB f)).inv = (λ_ f).hom := rfl

example (f : x ⟶ y) : (λ_ (toB f)).inv = (ρ_ f).hom := rfl

end Transparency

section Involution

example (B : Type u) : Coop (Coop B) = B := rfl

example : Co (Co B) = B := rfl

end Involution

end CategoryTheory.CoopTests
