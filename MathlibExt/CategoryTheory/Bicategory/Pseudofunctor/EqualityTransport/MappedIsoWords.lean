/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
import MathlibExt.CategoryTheory.Transport.MappedIsoWords
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Local pseudofunctor action on complete Iso words -/

namespace CategoryTheory

open Category Bicategory Pseudofunctor

universe uX vX wX uY vY wY

/-- The complete local pseudofunctor action maps the entire chosen Iso word and both boundaries. -/
theorem isTransportedIsoWord_map₂Iso
    {X : Type uX} [Bicategory.{wX, vX} X] {Y : Type uY} [Bicategory.{wY, vY} Y]
    (P : X ⥤ᵖ Y) {a b : X} {f g : a ⟶ b} (E : f ≅ g)
    {Rs : List (IsoWordRegion (a ⟶ b))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (P.map₂Iso E) (Rs.map (isoWordRegionMap (P.mapFunctor a b))) :=
  isTransportedIsoWord_mapIso (P.mapFunctor a b) E hE

end CategoryTheory
