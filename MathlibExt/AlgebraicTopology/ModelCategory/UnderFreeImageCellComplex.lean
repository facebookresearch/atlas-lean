/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageAttachCells

/-!
# Free-image cellular histories under a fixed object

A chosen base history of the carrier of an original under-arrow lifts on the same order. The
successors use the free attaching cofans, while the strict predecessor and whole cocones use
connected colimits. No preservation of discrete coproducts by the forgetful functor is needed.
-/

@[expose] public section

noncomputable section

universe w o t v u

open CategoryTheory Limits

namespace HomotopicalAlgebra.UnderFreeImageCellComplex

variable {C : Type u} [Category.{v} C] {D : C}
  {J : Type o} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} {A B : (j : J) → α j → C}
  {g : (j : J) → (k : α j) → A j k ⟶ B j k}
  {U V : Under D} {f : U ⟶ V} (c : RelativeCellComplex.{w} g f.right)

/-- Each structure map is the original source root followed by its original stage leg. -/
@[implicit_reducible]
def roots : (Functor.const J).obj D ⟶ c.F where
  app j := U.hom ≫ c.isoBot.inv ≫ c.F.map (homOfLE (bot_le : (⊥ : J) ≤ j))
  naturality j k a := by
    change 𝟙 D ≫ (U.hom ≫ c.isoBot.inv ≫ c.F.map (homOfLE bot_le)) =
      (U.hom ≫ c.isoBot.inv ≫ c.F.map (homOfLE bot_le)) ≫ c.F.map a
    simp only [Category.id_comp, Category.assoc, ← Functor.map_comp]
    rfl

/-- The original stages and transitions, with their actual roots. -/
@[implicit_reducible]
def diagram : J ⥤ Under D := Under.lift c.F (roots c)

/-- The actual original bottom chart lifted under the same root. -/
@[implicit_reducible]
def bottomIso : (diagram c).obj ⊥ ≅ U :=
  Under.isoMk c.isoBot (by
    change (U.hom ≫ c.isoBot.inv ≫ c.F.map (homOfLE (le_refl (⊥ : J)))) ≫
      c.isoBot.hom = U.hom
    have hmap : c.F.map (homOfLE (le_refl (⊥ : J))) = 𝟙 (c.F.obj ⊥) :=
      (congrArg (fun a : (⊥ : J) ⟶ ⊥ => c.F.map a) (Subsingleton.elim _ _)).trans
        (c.F.map_id ⊥)
    rw [hmap, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Every original whole leg is a morphism to the actual target of the supplied arrow. -/
theorem whole_leg_root (j : J) : (roots c).app j ≫ c.incl.app j = V.hom := by
  have leg := (Cocone.mk V.right c.incl).w (homOfLE (bot_le : (⊥ : J) ≤ j))
  change c.F.map (homOfLE bot_le) ≫ c.incl.app j = c.incl.app ⊥ at leg
  calc
    _ = U.hom ≫ c.isoBot.inv ≫ c.incl.app ⊥ := by
      change (U.hom ≫ c.isoBot.inv ≫ c.F.map (homOfLE bot_le)) ≫ c.incl.app j = _
      simp only [Category.assoc, leg]
    _ = U.hom ≫ f.right := congrArg (fun k => U.hom ≫ k) c.fac
    _ = _ := Under.w f

/-- Keep the given target object and every given whole leg. -/
@[implicit_reducible]
def wholeCocone : Cocone (diagram c) where
  pt := V
  ι :=
    { app j := Under.homMk (c.incl.app j) (whole_leg_root c j)
      naturality j k a := by
        apply Under.UnderMorphism.ext
        exact c.incl.naturality a }

/-- The whole cocone lifts its actual colimit witness through the connected projection. -/
def wholeIsColimit : IsColimit (wholeCocone c) := by
  letI : IsConnected J := IsFiltered.isConnected J
  apply isColimitOfReflects (Under.forget D)
  exact c.isColimit

/-- A strict predecessor cocone at an original successor limit keeps its colimit witness. -/
def strictIsColimit (j : J) (hj : Order.IsSuccLimit j) :
    IsColimit ((Set.principalSegIio j).cocone (diagram c)) := by
  have hb : (⊥ : J) < j := bot_lt_iff_ne_bot.mpr (by
    intro he
    subst j
    simp at hj)
  letI : Nonempty (Set.Iio j) := ⟨⟨⊥, hb⟩⟩
  letI : IsConnected (Set.Iio j) := IsFiltered.isConnected _
  apply isColimitOfReflects (Under.forget D)
  exact c.F.isColimitOfIsWellOrderContinuous j hj

variable [HasBinaryCoproducts C]

/-- Lift the original history to the actual under-arrow using its free-image family at each step. -/
@[implicit_reducible]
def history : RelativeCellComplex.{w} (fun j k => (Under.costar D).map (g j k)) f where
  F := diagram c
  isoBot := bottomIso c
  isWellOrderContinuous := ⟨fun j hj => ⟨strictIsColimit c j hj⟩⟩
  incl := (wholeCocone c).ι
  isColimit := wholeIsColimit c
  fac := Under.UnderMorphism.ext c.fac
  attachCells j hj := UnderFreeImageAttachCells.attachment D (c.attachCells j hj)

/-- The original transition is the underlying map of the lifted transition. -/
theorem map_right {j k : J} (a : j ⟶ k) : ((history c).F.map a).right = c.F.map a := rfl

/-- The original whole leg is the underlying map of the lifted whole leg. -/
theorem incl_right (j : J) : ((history c).incl.app j).right = c.incl.app j := rfl

/-- The strict predecessor leg uses the same original transition into the limit stage. -/
theorem strict_leg_right (j : J) (a : Set.Iio j) :
    (((Set.principalSegIio j).cocone (history c).F).ι.app a).right =
      c.F.map (homOfLE a.2.le) := rfl

/-- The successor record is the sealed free attachment on the very same original stage arrow. -/
theorem attach_at (j : J) (hj : ¬ IsMax j) :
    (history c).attachCells j hj = UnderFreeImageAttachCells.attachment D
      (f := (history c).F.map (homOfLE (Order.le_succ j))) (c.attachCells j hj) := rfl

/-- All occurrences keep their original stage, nonmaximality witness, and attachment index. -/
def cellsEquiv : c.Cells ≃ (history c).Cells where
  toFun a := ⟨a.j, a.hj, a.k⟩
  invFun a := ⟨a.j, a.hj, a.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact original dependent generator index is unchanged at every occurrence. -/
theorem cellsEquiv_label (a : c.Cells) : (cellsEquiv c a).i = a.i := rfl

end HomotopicalAlgebra.UnderFreeImageCellComplex
