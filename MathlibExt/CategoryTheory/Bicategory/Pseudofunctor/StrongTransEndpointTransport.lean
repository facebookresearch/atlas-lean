/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityStrongComponents

/-!
# Whole modification transport at equal original pseudofunctor endpoints

Transport changes only the endpoint types. Whiskering and its full
modification data retain the same components and naturality.
The resulting Iso forms of the existing whole whiskering equalities
allow actual original diagram equations to retype comparisons.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- Consecutive whole endpoint transports are the same direct endpoint transport. -/
theorem transportEndpoints_trans {F₀ F₁ F₂ G₀ G₁ G₂ : A ⥤ᵖ B}
    (hF₀ : F₀ = F₁) (hG₀ : G₀ = G₁) (hF₁ : F₁ = F₂) (hG₁ : G₁ = G₂)
    (η : F₂ ⟶ G₂) :
    transportEndpoints hF₀ hG₀ (transportEndpoints hF₁ hG₁ η) =
      transportEndpoints (hF₀.trans hF₁) (hG₀.trans hG₁) η := by
  cases hF₀
  cases hG₀
  cases hF₁
  cases hG₁
  rfl

/-- The entire right-whiskered value is unchanged by endpoint retyping. -/
theorem transportRight_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (η : F₁ ⟶ G₁) (Q : B ⥤ᵖ C) :
    HEq (pfWhiskerRight (transportEndpoints hF hG η) Q) (pfWhiskerRight η Q) := by
  cases hF
  cases hG
  rfl

/-- A whole right-functor equality retains the complete strong transformation. -/
theorem changeRight_heq {F G : A ⥤ᵖ B} (η : F ⟶ G) {L L' : B ⥤ᵖ C} (hL : L = L') :
    HEq (pfWhiskerRight η L) (pfWhiskerRight η L') := by
  cases hL
  rfl

/-- Right whiskering retains the same whole endpoint transport. -/
def transportRight {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (η : F₁ ⟶ G₁) (Q : B ⥤ᵖ C) :
    pfWhiskerRight (transportEndpoints hF hG η) Q ≅
      transportEndpoints (congrArg (fun F => F.comp Q) hF) (congrArg (fun G => G.comp Q) hG)
        (pfWhiskerRight η Q) := by
  cases hF
  cases hG
  exact Iso.refl _

/-- Left whiskering also preserves the complete transported naturality data. -/
def transportLeft {F₀ F₁ G₀ G₁ : B ⥤ᵖ C} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (η : F₁ ⟶ G₁) (K : A ⥤ᵖ B) :
    pfWhiskerLeft K (transportEndpoints hF hG η) ≅
      transportEndpoints (congrArg (fun F => K.comp F) hF) (congrArg (fun G => K.comp G) hG)
        (pfWhiskerLeft K η) := by
  cases hF
  cases hG
  exact Iso.refl _

/-- A whole right functor equation retypes the same entire whiskered transformation. -/
def changeRight {F G : A ⥤ᵖ B} (η : F ⟶ G) {L L' : B ⥤ᵖ C} (hL : L = L') :
    pfWhiskerRight η L ≅
      transportEndpoints (congrArg (fun H => F.comp H) hL) (congrArg (fun H => G.comp H) hL)
        (pfWhiskerRight η L') := by
  cases hL
  exact Iso.refl _

/-- A whole left functor equation retains every component and the full naturality field. -/
def changeLeft {F G : B ⥤ᵖ C} (η : F ⟶ G) {K K' : A ⥤ᵖ B} (hK : K = K') :
    pfWhiskerLeft K η ≅
      transportEndpoints (congrArg (fun H => H.comp F) hK) (congrArg (fun H => H.comp G) hK)
        (pfWhiskerLeft K' η) := by
  cases hK
  exact Iso.refl _

/-- The existing whole right-whiskering equality gives its actual invertible modification. -/
def rightComposite {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerRight η L) Q ≅
      transportEndpoints (comp_assoc F L Q) (comp_assoc G L Q) (pfWhiskerRight η (L.comp Q)) :=
  ((eqToIso (eq_of_heq ((transportEndpoints_heq ((comp_assoc F L Q)) ((comp_assoc G L Q)) ((pfWhiskerRight η (L.comp
    Q)))).symm.trans ((pfWhiskerRight_comp_pf η).symm))))).symm

/-- Mixed whole whiskering gives a modification with all original equality corners explicit. -/
def mixed {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerLeft K η) Q ≅
      transportEndpoints (comp_assoc K F Q) (comp_assoc K G Q) (pfWhiskerLeft K (pfWhiskerRight η Q)) :=
  ((eqToIso (eq_of_heq ((transportEndpoints_heq ((comp_assoc K F Q)) ((comp_assoc K G Q)) ((pfWhiskerLeft K
    (pfWhiskerRight η Q)))).symm.trans ((pfWhiskerRight_pfWhiskerLeft η).symm))))).symm

/-- Transporting a whole equality transformation gives that same equality transformation. -/
def transportEquality {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (h : F₁ = G₁) :
    transportEndpoints hF hG (equalityStrong h) ≅ equalityStrong (hF.trans (h.trans hG.symm)) := by
  cases hF
  cases hG
  cases h
  exact Iso.refl _

/-- The actual mapId modification compares the two complete right images of an equality transformation. -/
def equalityRight {F G : A ⥤ᵖ B} (h : F = G) (Q : B ⥤ᵖ C) :
    pfWhiskerRight (equalityStrong h) Q ≅ equalityStrong (congrArg (fun F => F.comp Q) h) := by
  cases h
  exact pfWhiskerRightOne F Q

/-- Left precomposition retains the equality transformation literally. -/
def equalityLeft {F G : B ⥤ᵖ C} (h : F = G) (K : A ⥤ᵖ B) :
    pfWhiskerLeft K (equalityStrong h) ≅ equalityStrong (congrArg (fun F => K.comp F) h) := by
  cases h
  exact eqToIso (pfWhiskerLeft_one K F)

/-- Left precomposition is an ordinary functor on the whole modification categories. -/
def leftWhiskeringFunctor (K : A ⥤ᵖ B) (F G : B ⥤ᵖ C) :
    (F ⟶ G) ⥤ (K.comp F ⟶ K.comp G) where
  obj η := pfWhiskerLeft K η
  map Γ := pfWhiskerLeftMod K Γ
  map_id η := pfWhiskerLeftMod_id K η
  map_comp Γ Δ := pfWhiskerLeftMod_comp K Γ Δ

end CategoryTheory.Pseudofunctor.StrongTrans
