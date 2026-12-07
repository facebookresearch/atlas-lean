/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Transport.IsoWords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport

/-! # Whole modification words through the same complete pseudofunctor endpoint records -/

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]

/-- Both entire pseudofunctor records transport every complete region with its two boundaries. -/
def isoWordRegionTransportEndpoints {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (R : IsoWordRegion (StrongTrans F₁ G₁)) :
    IsoWordRegion (StrongTrans F₀ G₀) := by
  cases hF
  cases hG
  exact R

/-- The whole modification Iso keeps its transported region and all four records. -/
theorem isoWordRegionTransportEndpoints_ofIso {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y}
    (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ θ₀ : StrongTrans F₀ G₀} {η₁ θ₁ : StrongTrans F₁ G₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁) (E : η₁ ≅ θ₁) :
    isoWordRegionTransportEndpoints hF hG (isoWordRegionOf E) =
      isoWordRegionOf (transportIsoEndpoints hF hG hη hθ E) := by
  cases hF
  cases hG
  have hηEq : η₀ = η₁ := eq_of_heq hη
  have hθEq : θ₀ = θ₁ := eq_of_heq hθ
  cases hηEq
  cases hθEq
  rfl

/-- Every chronological Iso is retained under all four whole endpoint records. -/
theorem isTransportedIsoWord_transportIsoEndpoints {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y}
    (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ θ₀ : StrongTrans F₀ G₀} {η₁ θ₁ : StrongTrans F₁ G₁}
    (hη : HEq η₀ η₁) (hθ : HEq θ₀ θ₁) (E : η₁ ≅ θ₁)
    {Rs : List (IsoWordRegion (StrongTrans F₁ G₁))} (hE : IsTransportedIsoWord E Rs) :
    IsTransportedIsoWord (transportIsoEndpoints hF hG hη hθ E)
      (Rs.map (isoWordRegionTransportEndpoints hF hG)) := by
  cases hF
  cases hG
  have hηEq : η₀ = η₁ := eq_of_heq hη
  have hθEq : θ₀ = θ₁ := eq_of_heq hθ
  cases hηEq
  cases hθEq
  change IsTransportedIsoWord E (Rs.map (fun R => R))
  have hMap : Rs.map (fun R => R) = Rs := by
    clear hE
    induction Rs with
    | nil => rfl
    | cons R Rs ih =>
      change R :: Rs.map (fun R => R) = R :: Rs
      rw [ih]
  rw [hMap]
  exact hE

end CategoryTheory.Pseudofunctor.StrongTrans
