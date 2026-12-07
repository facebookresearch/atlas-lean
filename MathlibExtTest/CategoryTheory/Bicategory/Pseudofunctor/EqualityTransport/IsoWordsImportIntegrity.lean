/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.WhiskeredIsoWords

/-!
# Ordinary clients of the mapped and whiskered complete Iso words

Every region of a chronological Iso word is carried by the local action of a
pseudofunctor and by both bicategorical whiskerings. All six source and target
universe levels stay independent, both bicategories are arbitrary, and the
whiskered regions are compared as whole regions — both boundaries and the
chosen Iso — not only through their endpoints.
-/

noncomputable section

namespace CategoryTheory.Tests.EqualityTransportIsoWordsImportIntegrity

open Category Bicategory Pseudofunctor

universe uX vX wX uY vY wY u v w

variable {X : Type uX} [Bicategory.{wX, vX} X] {Y : Type uY} [Bicategory.{wY, vY} Y]
  {B : Type u} [Bicategory.{w, v} B]

example (P : X ⥤ᵖ Y) {a b : X} {f g : a ⟶ b} (E : f ≅ g)
    {Rs : List (IsoWordRegion (a ⟶ b))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (P.map₂Iso E) (Rs.map (isoWordRegionMap (P.mapFunctor a b))) :=
  isTransportedIsoWord_map₂Iso P E hE

example {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (E : g ≅ h)
    {Rs : List (IsoWordRegion (b ⟶ c))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (whiskerLeftIso f E) (Rs.map (isoWordRegionWhiskerLeft f)) :=
  isTransportedIsoWord_whiskerLeft f E hE

example {a b c : B} {f g : a ⟶ b} (E : f ≅ g) (h : b ⟶ c)
    {Rs : List (IsoWordRegion (a ⟶ b))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (whiskerRightIso E h)
      (Rs.map (fun R => isoWordRegionWhiskerRight R h)) :=
  isTransportedIsoWord_whiskerRight E h hE

example {a b c : B} (f : a ⟶ b) (R : IsoWordRegion (b ⟶ c)) :
    isoWordRegionWhiskerLeft f R = ⟨f ≫ R.1, f ≫ R.2.1, whiskerLeftIso f R.2.2⟩ :=
  rfl

example {a b c : B} (R : IsoWordRegion (a ⟶ b)) (h : b ⟶ c) :
    isoWordRegionWhiskerRight R h = ⟨R.1 ≫ h, R.2.1 ≫ h, whiskerRightIso R.2.2 h⟩ :=
  rfl

example (P : X ⥤ᵖ Y) {a b : X} {f g : a ⟶ b} (E : f ≅ g) (hE : IsEqualityTransport E) :
    IsTransportedIsoWord (P.map₂Iso E)
      (([] : List (IsoWordRegion (a ⟶ b))).map (isoWordRegionMap (P.mapFunctor a b))) :=
  isTransportedIsoWord_map₂Iso P E hE

end CategoryTheory.Tests.EqualityTransportIsoWordsImportIntegrity

#print axioms CategoryTheory.isTransportedIsoWord_map₂Iso
#print axioms CategoryTheory.isTransportedIsoWord_whiskerLeft
#print axioms CategoryTheory.isTransportedIsoWord_whiskerRight
