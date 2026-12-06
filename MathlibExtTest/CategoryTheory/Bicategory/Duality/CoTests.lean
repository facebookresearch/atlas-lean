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

import MathlibExt.CategoryTheory.Bicategory.Duality.Co
/-!
# `Co` transparency regression tests

Guards that `Co B` remains definitionally transparent for objects, 1-cells,
2-cells, identities, composition, whiskerings, and that `Co (Co B) = B`
definitionally. Extracted from production `Duality.Co` to keep production
free of embedded examples.
-/

namespace CategoryTheory.CoTests

open CategoryTheory CategoryTheory.Bicategory
open Co

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Transparency

variable {x y z : Co B}

example : (x ⟶ y) = CoHom x y := rfl

example (f g : x ⟶ y) : (f ⟶ g) = (toB g ⟶ toB f) := rfl

example (f : x ⟶ y) : (𝟙 f : f ⟶ f) = 𝟙 (toB f) := rfl

example (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g : x ⟶ z) = ((toB f ≫ toB g : _) : CoHom x z) := rfl

example (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) : (f ◁ η) = toB f ◁ η := rfl

example {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) : (η ▷ h) = η ▷ toB h := rfl

end Transparency

section Involution

variable (B)

example : Co (Co B) = B := rfl

example (a b : Co (Co B)) : (a ⟶ b) = CoHom (a := (a : Co B)) (b := (b : Co B)) := rfl

end Involution

end CategoryTheory.CoTests
