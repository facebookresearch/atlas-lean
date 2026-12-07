/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Cells

/-!
# Locally three-discrete tricategory-cell tests

These clients recover `TricategoryCells`, exercise the four underlying coherence equalities, and
pin the equality-induced modification components.
-/

namespace CategoryTheory.LocallyThreeDiscrete.CellsTests

universe w v u

variable (B : Type u) [Bicategory.{w, v} B]

example : TricategoryCells.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example {a b c d e : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i = TricategoryData.pentTgt f g h i :=
  LocallyThreeDiscrete.pentagonator_eq f g h i

example {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc f g = 𝟙 (f ≫ g) :=
  LocallyThreeDiscrete.unitor_eq f g

example {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.lUnitSrc f g = TricategoryData.lUnitTgt f g :=
  LocallyThreeDiscrete.leftUnitorComp_eq f g

example {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.rUnitSrc f g = TricategoryData.rUnitTgt f g :=
  LocallyThreeDiscrete.rightUnitorComp_eq f g

example {a b c d e : LocallyThreeDiscrete B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (TricategoryCells.pentagonator f g h i).hom =
      eqToHom (LocallyThreeDiscrete.pentagonator_eq f g h i) :=
  LocallyThreeDiscrete.pentagonator_hom f g h i

example {a b c : LocallyThreeDiscrete B} (f : a ⟶ b) (g : b ⟶ c) :
    (TricategoryCells.unitor f g).hom =
      eqToHom (LocallyThreeDiscrete.unitor_eq f g) :=
  LocallyThreeDiscrete.unitor_hom f g

end CategoryTheory.LocallyThreeDiscrete.CellsTests
