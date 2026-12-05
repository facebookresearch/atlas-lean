/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
public import Mathlib.Order.SuccPred.WithBot

/-!
# Adjoining the supplied endpoint to an original ordered diagram

The added top is the point of the supplied cocone. Every old stage and map is
unchanged, and each map to the new top is the corresponding supplied leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w

variable {O : Type w} [LinearOrder O] {C : Type u} [Category.{v} C]
  {F : O ⥤ C} (s : Cocone F)

/-- The old stages are unchanged and the added top is the supplied apex. -/
def stage : WithTop O → C
  | none => s.pt
  | some i => F.obj i

/-- A transition into the new top is precisely the supplied cocone leg. -/
def transition : ∀ {i j : WithTop O}, (i ⟶ j) → (stage s i ⟶ stage s j)
  | none, none, _ => 𝟙 _
  | none, some j, h => (WithTop.not_top_le_coe j (leOfHom h)).elim
  | some i, none, _ => s.ι.app i
  | some i, some j, h => F.map (homOfLE (WithTop.coe_le_coe.mp (leOfHom h)) : i ⟶ j)

/-- Extend the original diagram by its actual supplied cocone. -/
def diagram : WithTop O ⥤ C where
  obj := stage s
  map := transition s
  map_id i := by
    cases i with
    | top => rfl
    | coe i =>
      change F.map (homOfLE (le_refl i)) = 𝟙 (F.obj i)
      exact (congrArg F.map (Subsingleton.elim _ (𝟙 i))).trans (F.map_id i)
  map_comp {i j l} h k := by
    cases i with
    | top =>
      cases j with
      | top =>
        cases l with
        | top => exact (Category.id_comp _).symm
        | coe l => exact (WithTop.not_top_le_coe l (leOfHom k)).elim
      | coe j => exact (WithTop.not_top_le_coe j (leOfHom h)).elim
    | coe i =>
      cases j with
      | top =>
        cases l with
        | top => exact (Category.comp_id _).symm
        | coe l => exact (WithTop.not_top_le_coe l (leOfHom k)).elim
      | coe j =>
        cases l with
        | top =>
          exact (s.w (homOfLE (WithTop.coe_le_coe.mp (leOfHom h)) : i ⟶ j)).symm
        | coe l =>
          exact (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_comp _ _)

/-- Every old transition is the original map. -/
theorem diagram_oldMap {i j : O} (h : i ⟶ j) :
    (diagram s).map (WithTop.coe_mono.functor.map h) = F.map h :=
  congrArg F.map (Subsingleton.elim _ _)

/-- Each map to the new top is the original cocone leg. -/
theorem diagram_topMap (i : O) :
    (diagram s).map (homOfLE (le_top : (i : WithTop O) ≤ ⊤)) = s.ι.app i := rfl

/-- The whole extended endpoint cocone has the literal supplied point. -/
def endpoint : Cocone (diagram s) where
  pt := s.pt
  ι :=
    { app := fun i => (diagram s).map (homOfLE (le_top : i ≤ ⊤))
      naturality := by
        intro i j h
        change (diagram s).map h ≫ (diagram s).map (homOfLE (le_top : j ≤ ⊤)) =
          (diagram s).map (homOfLE (le_top : i ≤ ⊤)) ≫ 𝟙 s.pt
        exact ((diagram s).map_comp _ _).symm.trans
          ((congrArg (diagram s).map (Subsingleton.elim _ _)).trans
            (Category.comp_id _).symm) }

/-- The whole extended endpoint is colimiting, with the actual top leg as the descender. -/
def endpointIsColimit : IsColimit (endpoint s) where
  desc t := t.ι.app ⊤
  fac t i := t.w (homOfLE (le_top : i ≤ ⊤))
  uniq t m hm := by
    have h : (endpoint s).ι.app ⊤ = 𝟙 s.pt := by
      let u : (⊤ : WithTop O) ⟶ ⊤ := homOfLE le_rfl
      change (diagram s).map u = 𝟙 s.pt
      exact (congrArg (diagram s).map (Subsingleton.elim u (𝟙 _))).trans
        ((diagram s).map_id ⊤)
    exact (Category.id_comp m).symm.trans
      ((congrArg (fun f => f ≫ m) h).symm.trans (hm ⊤))

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
