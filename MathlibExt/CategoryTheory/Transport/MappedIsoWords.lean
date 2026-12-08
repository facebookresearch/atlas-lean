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

public import MathlibExt.CategoryTheory.Transport.IsoWords

@[expose] public section

/-! # Mapping complete chronological Iso words through their actual full functors -/

noncomputable section

namespace CategoryTheory

open Category

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- The complete region is mapped with both original boundaries and its whole selected Iso. -/
def isoWordRegionMap (F : C ⥤ D) (R : IsoWordRegion C) : IsoWordRegion D :=
  ⟨F.obj R.1, F.obj R.2.1, F.mapIso R.2.2⟩

/-- A full functor maps every original chronological region and every actual equality corridor. -/
theorem isTransportedIsoWord_mapIso (F : C ⥤ D) {a b : C} (E : a ≅ b)
    {Rs : List (IsoWordRegion C)} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (F.mapIso E) (Rs.map (isoWordRegionMap F)) := by
  induction Rs generalizing a b with
  | nil =>
      exact isEqualityTransport_mapIso F hE
  | cons R Rs ih =>
      rcases hE with ⟨p, tail, hE, hTail⟩
      cases p
      refine ⟨rfl, F.mapIso tail, ?_, ih tail hTail⟩
      rw [hE]
      apply Iso.ext
      change F.map (𝟙 R.1 ≫ R.2.2.hom ≫ tail.hom) =
        𝟙 (F.obj R.1) ≫ F.map R.2.2.hom ≫ F.map tail.hom
      rw [Category.id_comp, F.map_comp, Category.id_comp]

end CategoryTheory
