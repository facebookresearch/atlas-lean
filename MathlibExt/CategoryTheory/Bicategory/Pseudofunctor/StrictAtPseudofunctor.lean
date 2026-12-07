/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # The complete strict bundle at a specified pseudofunctor -/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe uA vA wA uB vB wB uC vC wC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

namespace StrictPseudofunctor

/-- Retain the exact specified pseudofunctor as the parent of its strict bundle. -/
def atPseudofunctor (P : A ⥤ᵖ B) (I : StrictPseudofunctor A B)
    (h : I.toStrictlyUnitaryPseudofunctor.toPseudofunctor = P) : StrictPseudofunctor A B where
  toStrictlyUnitaryPseudofunctor :=
    { toPseudofunctor := P
      map_id := by cases h; exact I.map_id
      mapId_eq_eqToIso := by cases h; exact I.mapId_eq_eqToIso }
  map_comp := by cases h; exact I.map_comp
  mapComp_eq_eqToIso := by cases h; exact I.mapComp_eq_eqToIso

end StrictPseudofunctor

end CategoryTheory
