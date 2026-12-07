/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.MappedIsoWords

/-! # Complete chronological Iso words under the original bicategorical whiskerings -/

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B]

private def leftWordFunctor {a b c : B} (f : a ⟶ b) : (b ⟶ c) ⥤ (a ⟶ c) where
  obj g := f ≫ g
  map η := f ◁ η
  map_id g := whiskerLeft_id f g
  map_comp η υ := whiskerLeft_comp f η υ

private def rightWordFunctor {a b c : B} (h : b ⟶ c) : (a ⟶ b) ⥤ (a ⟶ c) where
  obj f := f ≫ h
  map η := η ▷ h
  map_id f := id_whiskerRight f h
  map_comp η υ := comp_whiskerRight η υ h

/-- Every original full region keeps the entire selected left-whiskered Iso. -/
def isoWordRegionWhiskerLeft {a b c : B} (f : a ⟶ b) (R : IsoWordRegion (b ⟶ c)) :
    IsoWordRegion (a ⟶ c) := ⟨f ≫ R.1, f ≫ R.2.1, whiskerLeftIso f R.2.2⟩

/-- Every original full region keeps the entire selected right-whiskered Iso. -/
def isoWordRegionWhiskerRight {a b c : B} (R : IsoWordRegion (a ⟶ b)) (h : b ⟶ c) :
    IsoWordRegion (a ⟶ c) := ⟨R.1 ≫ h, R.2.1 ≫ h, whiskerRightIso R.2.2 h⟩

/-- The whole original left action preserves all chronological regions and equality corridors. -/
theorem isTransportedIsoWord_whiskerLeft {a b c : B} (f : a ⟶ b)
    {g h : b ⟶ c} (E : g ≅ h) {Rs : List (IsoWordRegion (b ⟶ c))}
    (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (whiskerLeftIso f E) (Rs.map (isoWordRegionWhiskerLeft f)) :=
  isTransportedIsoWord_mapIso (leftWordFunctor f) E hE

/-- The whole original right action retains the same chosen regions and actual boundaries. -/
theorem isTransportedIsoWord_whiskerRight {a b c : B} {f g : a ⟶ b}
    (E : f ≅ g) (h : b ⟶ c) {Rs : List (IsoWordRegion (a ⟶ b))}
    (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (whiskerRightIso E h)
      (Rs.map (fun R => isoWordRegionWhiskerRight R h)) :=
  isTransportedIsoWord_mapIso (rightWordFunctor h) E hE

end CategoryTheory
