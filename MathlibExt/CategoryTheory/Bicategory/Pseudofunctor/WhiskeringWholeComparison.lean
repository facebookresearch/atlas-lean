/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransportWhiskering
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityStrongComponents
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport

/-!
# Actual whole whiskering and equality transport for original comparisons

Whole modification Isos retain both directions under prewhiskering.
Full endpoint equalities commute with this operation, and the two orders
of prewhiskering and postwhiskering keep the SAME complete transformation.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The SAME whole modification Iso is prewhiskered with both actual directions. -/
def pfWhiskerLeftIso (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H}
    (e : η ≅ θ) : pfWhiskerLeft F η ≅ pfWhiskerLeft F θ where
  hom := pfWhiskerLeftMod F e.hom
  inv := pfWhiskerLeftMod F e.inv
  hom_inv_id := congrArg (pfWhiskerLeftMod F) e.hom_inv_id
  inv_hom_id := congrArg (pfWhiskerLeftMod F) e.inv_hom_id

/-- The left whiskering functor maps an isomorphism to the whole left-whiskered comparison. -/
theorem leftWhiskeringFunctor_mapIso (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H}
    (e : η ≅ θ) : (StrongTrans.leftWhiskeringFunctor F G H).mapIso e = pfWhiskerLeftIso F e :=
  Iso.ext rfl

/-- Whole first-image pasting retains the SAME full transformation in either whiskering order. -/
theorem pfWhiskerLeft_pfWhiskerRight (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C}
    (η : G ⟶ H) {D : Type uD} [Bicategory.{wD, vD} D] (Q : C ⥤ᵖ D) :
    HEq (pfWhiskerRight (pfWhiskerLeft F η) Q) (pfWhiskerLeft F (pfWhiskerRight η Q)) :=
  pfWhiskerRight_pfWhiskerLeft η

namespace StrongTrans

/-- The actual complete endpoint transport commutes with whole prewhiskering. -/
theorem transportEndpoints_pfWhiskerLeft (K : A ⥤ᵖ B) {F F' G G' : B ⥤ᵖ C}
    (hF : F = F') (hG : G = G') (η : F' ⟶ G') :
    pfWhiskerLeft K (transportEndpoints hF hG η) =
      transportEndpoints (congrArg (fun L => K.comp L) hF) (congrArg (fun L => K.comp L) hG)
        (pfWhiskerLeft K η) := by
  cases hF
  cases hG
  rfl

end StrongTrans

/-- The full equality comparison itself is retained by complete endpoint transport. -/
theorem transportEndpoints_equalityStrong {F F' G G' : A ⥤ᵖ B}
    (hF : F = F') (hG : G = G') (h : F' = G') :
    StrongTrans.transportEndpoints hF hG (equalityStrong h) =
      equalityStrong (hF.trans (h.trans hG.symm)) := by
  cases hF
  cases hG
  rfl

/-- The SAME whole equality transformation is retained under actual precomposition. -/
theorem pfWhiskerLeft_equalityStrong (K : A ⥤ᵖ B) {F G : B ⥤ᵖ C} (h : F = G) :
    pfWhiskerLeft K (equalityStrong h) = equalityStrong (congrArg (fun L => K.comp L) h) := by
  cases h
  rfl

end CategoryTheory.Pseudofunctor
