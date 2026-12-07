/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos

/-! # Original pseudofunctor comparisons under composition -/

namespace CategoryTheory

open Category Bicategory Pseudofunctor

universe uX vX wX uY vY wY uZ vZ wZ

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {Z : Type uZ} [Bicategory.{wZ, vZ} Z]

/-- The composed identity comparison retains both actual mapId comparisons. -/
theorem isEqualityTransport_compMapId (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z) (a : X)
    (hP : IsEqualityTransport (P.mapId a))
    (hQ : IsEqualityTransport (Q.mapId (P.obj a))) :
    IsEqualityTransport ((P.comp Q).mapId a) :=
  isEqualityTransport_trans (isEqualityTransport_map₂Iso Q hP) hQ

/-- The composed compositor retains the mapped first compositor and the actual second slot. -/
theorem isEqualityTransport_compMapComp (P : X ⥤ᵖ Y) (Q : Y ⥤ᵖ Z)
    {a b c : X} (f : a ⟶ b) (g : b ⟶ c)
    (hP : IsEqualityTransport (P.mapComp f g))
    (hQ : IsEqualityTransport (Q.mapComp (P.map f) (P.map g))) :
    IsEqualityTransport ((P.comp Q).mapComp f g) :=
  isEqualityTransport_trans (isEqualityTransport_map₂Iso Q hP) hQ

end CategoryTheory
