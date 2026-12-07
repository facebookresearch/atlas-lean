/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.EvaluatedIsos

/-!
# Ordinary consumers of complete evaluated equality isomorphisms

The three bicategories are arbitrary and retain independent universe triples.
The consumers preserve the whole selected Iso, both endpoint equalities, both
transformation endpoints, and the actual interchanger and postcomposition comparisons.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.Tests.EvaluatedIsosImportIntegrity

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY uZ vZ wZ

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {Z : Type uZ} [Bicategory.{wZ, vZ} Z]

example {F G : X ⥤ᵖ Y} {η υ : F ⟶ G} (I : η ≅ υ) (x : X)
    (hI : IsEqualityTransport I) : IsEqualityTransport (modIsoApp I x) :=
  isEqualityTransport_modIsoApp I x hI

example {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (a : X)
    (hI : IsEqualityTransport (modIsoApp I a)) :
    IsEqualityTransport
      (modIsoApp (StrongTrans.transportIsoEndpoints hF hG hη hυ I) a) :=
  isEqualityTransport_modIsoApp_transport hF hG hη hυ I a hI

example {F F' : X ⥤ᵖ Y} {G G' : Y ⥤ᵖ Z} (η : F ⟶ F') (θ : G ⟶ G') (a : X)
    (hNat : IsEqualityTransport (θ.naturality (η.app a))) :
    IsEqualityTransport (modIsoApp (interchanger η θ) a) :=
  isEqualityTransport_modIsoApp_interchanger η θ a hNat

example {F G : X ⥤ᵖ Y} {η υ : F ⟶ G} (I : η ≅ υ)
    (hI : ∀ a, IsEqualityTransport (modIsoApp I a)) : IsEqualityTransport I :=
  isEqualityTransport_of_modIsoApp I hI

example {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (hI : IsEqualityTransport I) :
    IsEqualityTransport (StrongTrans.transportIsoEndpoints hF hG hη hυ I) :=
  isEqualityTransport_transportIsoEndpoints hF hG hη hυ I hI

example (P : X ⥤ᵖ Y) {F G : Y ⥤ᵖ Z} {η υ : F ⟶ G} (I : η ≅ υ)
    (hI : IsEqualityTransport I) : IsEqualityTransport (pfWhiskerLeftIso P I) :=
  isEqualityTransport_pfWhiskerLeftIso P I hI

example (P : Y ⥤ᵖ Z) {F G : X ⥤ᵖ Y} {η υ : F ⟶ G} (I : η ≅ υ)
    (hI : IsEqualityTransport I) : IsEqualityTransport (pfWhiskerRightIso P I) :=
  isEqualityTransport_pfWhiskerRightIso P I hI

example (P : Y ⥤ᵖ Z) {F G H : X ⥤ᵖ Y} (η : F ⟶ G) (υ : G ⟶ H)
    (hComp : ∀ a, IsEqualityTransport (P.mapComp (η.app a) (υ.app a))) :
    IsEqualityTransport (pfWhiskerRightVcomp η υ P) :=
  isEqualityTransport_pfWhiskerRightVcomp P η υ hComp

end CategoryTheory.Pseudofunctor.Tests.EvaluatedIsosImportIntegrity

#print axioms CategoryTheory.isEqualityTransport_modIsoApp
#print axioms CategoryTheory.isEqualityTransport_modIsoApp_transport
#print axioms CategoryTheory.isEqualityTransport_modIsoApp_interchanger
#print axioms CategoryTheory.isEqualityTransport_of_modIsoApp
#print axioms CategoryTheory.isEqualityTransport_transportIsoEndpoints
#print axioms CategoryTheory.isEqualityTransport_pfWhiskerLeftIso
#print axioms CategoryTheory.isEqualityTransport_pfWhiskerRightIso
#print axioms CategoryTheory.isEqualityTransport_pfWhiskerRightVcomp
