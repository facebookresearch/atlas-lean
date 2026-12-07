/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.ModificationWords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.WhiskeredIsoWords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoAppComposition
import MathlibExt.CategoryTheory.Transport.IsoWordOperations
import MathlibExt.CategoryTheory.Bicategory.PaddedIsoWords

/-!
# Entire modification words through their actual component and endpoint records

Full weak pseudofunctors, complete strong transformations and all four
endpoint records are retained. Component evaluation preserves every region
and the actual left and right whiskerings. Refining a retained region uses
its own whole word and keeps the original two outside equality corridors.
-/

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uC vC uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]

/-- Both full original PF records transport the complete evaluated region and its actual carrier. -/
def isoWordRegionTransportAppEndpoints {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (x : X)
    (R : IsoWordRegion (F₁.obj x ⟶ G₁.obj x)) : IsoWordRegion (F₀.obj x ⟶ G₀.obj x) := by
  cases hF
  cases hG
  exact R

/-- The actual whole transported modification word retains all four full endpoint records on evaluation. -/
theorem isTransportedIsoWord_modIsoApp_transportEndpoints {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y}
    (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (x : X)
    {Rs : List (IsoWordRegion (F₁.obj x ⟶ G₁.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (StrongTrans.transportIsoEndpoints hF hG hη hυ I) x)
      (Rs.map (isoWordRegionTransportAppEndpoints hF hG x)) := by
  cases hF
  cases hG
  cases eq_of_heq hη
  cases eq_of_heq hυ
  change IsTransportedIsoWord (modIsoApp I x) (Rs.map (fun R => R))
  have hMap : Rs.map (fun R => R) = Rs := by
    clear hI
    induction Rs with
    | nil => rfl
    | cons R Rs ih =>
      change R :: Rs.map (fun R => R) = R :: Rs
      rw [ih]
  rw [hMap]
  exact hI

/-- The complete original left-whiskered component keeps every region and its actual prefix. -/
theorem isTransportedIsoWord_modIsoApp_whiskerLeft {F G H : X ⥤ᵖ Y}
    (η : F ⟶ G) {θ υ : G ⟶ H} (I : θ ≅ υ) (x : X)
    {Rs : List (IsoWordRegion (G.obj x ⟶ H.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (whiskerLeftIso η I) x)
      (Rs.map (isoWordRegionWhiskerLeft (η.app x))) := by
  have h := Pseudofunctor.modIsoApp_whiskerLeftIso η I x
  rw [h]
  exact isTransportedIsoWord_whiskerLeft (η.app x) (modIsoApp I x) hI

/-- The complete original right-whiskered component retains every region and its unchanged suffix. -/
theorem isTransportedIsoWord_modIsoApp_whiskerRight {F G H : X ⥤ᵖ Y}
    {η θ : F ⟶ G} (I : η ≅ θ) (υ : G ⟶ H) (x : X)
    {Rs : List (IsoWordRegion (F.obj x ⟶ G.obj x))}
    (hI : IsTransportedIsoWord (modIsoApp I x) Rs) :
    IsTransportedIsoWord (modIsoApp (whiskerRightIso I υ) x)
      (Rs.map fun R => isoWordRegionWhiskerRight R (υ.app x)) := by
  have h := Pseudofunctor.modIsoApp_whiskerRightIso I υ x
  rw [h]
  exact isTransportedIsoWord_whiskerRight (modIsoApp I x) (υ.app x) hI

end CategoryTheory
