/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.EvaluatedModificationWords

/-!
# Ordinary clients of the modification and evaluated modification words

The two endpoint-transport producers have no original direct suite, so these
ordinary clients state each of their results at its full signature: all four
whole pseudofunctor records and both complete strong transformations are kept,
every region of a chronological word is carried, and component evaluation is
compared against both whiskerings. Six universe levels stay independent and
both bicategories are arbitrary. Reflexive endpoint records leave a region
unchanged, which pins the transport direction.
-/

noncomputable section

namespace CategoryTheory.Tests.EqualityTransportModificationWordsImportIntegrity

open Category Bicategory Pseudofunctor
open Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X] {Y : Type uY} [Bicategory.{wY, vY} Y]

example {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ θ₀ : StrongTrans F₀ G₀} {η₁ θ₁ : StrongTrans F₁ G₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁) (E : η₁ ≅ θ₁) :
    isoWordRegionTransportEndpoints hF hG (isoWordRegionOf E) =
      isoWordRegionOf (transportIsoEndpoints hF hG hη hθ E) :=
  isoWordRegionTransportEndpoints_ofIso hF hG hη hθ E

example {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ θ₀ : StrongTrans F₀ G₀} {η₁ θ₁ : StrongTrans F₁ G₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁) (E : η₁ ≅ θ₁)
    {Rs : List (IsoWordRegion (StrongTrans F₁ G₁))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (transportIsoEndpoints hF hG hη hθ E)
      (Rs.map (isoWordRegionTransportEndpoints hF hG)) :=
  isTransportedIsoWord_transportIsoEndpoints hF hG hη hθ E hE

example {F G : X ⥤ᵖ Y} (R : IsoWordRegion (StrongTrans F G)) :
    isoWordRegionTransportEndpoints (rfl : F = F) (rfl : G = G) R = R :=
  rfl

example {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (x : X)
    {Rs : List (IsoWordRegion (F₁.obj x ⟶ G₁.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (StrongTrans.transportIsoEndpoints hF hG hη hυ I) x)
      (Rs.map (isoWordRegionTransportAppEndpoints hF hG x)) :=
  isTransportedIsoWord_modIsoApp_transportEndpoints hF hG hη hυ I x hI

example {F G H : X ⥤ᵖ Y} (η : F ⟶ G) {θ υ : G ⟶ H} (I : θ ≅ υ) (x : X)
    {Rs : List (IsoWordRegion (G.obj x ⟶ H.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (whiskerLeftIso η I) x)
      (Rs.map (isoWordRegionWhiskerLeft (η.app x))) :=
  isTransportedIsoWord_modIsoApp_whiskerLeft η I x hI

example {F G H : X ⥤ᵖ Y} {η θ : F ⟶ G} (I : η ≅ θ) (υ : G ⟶ H) (x : X)
    {Rs : List (IsoWordRegion (F.obj x ⟶ G.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (whiskerRightIso I υ) x)
      (Rs.map fun R => isoWordRegionWhiskerRight R (υ.app x)) :=
  isTransportedIsoWord_modIsoApp_whiskerRight I υ x hI

example {F G : X ⥤ᵖ Y} (x : X) (R : IsoWordRegion (F.obj x ⟶ G.obj x)) :
    isoWordRegionTransportAppEndpoints (rfl : F = F) (rfl : G = G) x R = R :=
  rfl

end CategoryTheory.Tests.EqualityTransportModificationWordsImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.isoWordRegionTransportEndpoints_ofIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.isTransportedIsoWord_transportIsoEndpoints
#print axioms CategoryTheory.isTransportedIsoWord_modIsoApp_transportEndpoints
#print axioms CategoryTheory.isTransportedIsoWord_modIsoApp_whiskerLeft
#print axioms CategoryTheory.isTransportedIsoWord_modIsoApp_whiskerRight
