/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Order.SuccPred.Basic

/-!
# Successor arrows under an order isomorphism

Reindexing an ordered diagram changes the target of a successor arrow by
the actual equality between the reindexed successor and the successor of
the reindexed vertex. The induced arrow isomorphism uses that equality
and the supplied equality of diagrams. A transformation on a common order
therefore gives a square on the actual successor arrows on both orders.
-/

@[expose] public section

set_option autoImplicit false

namespace CategoryTheory.OriginalSuccessorReindexing

universe u v w w' w''

variable {C : Type u} [Category.{v} C]
  {J : Type w} [PartialOrder J] [SuccOrder J]
  {K : Type w'} [PartialOrder K] [SuccOrder K]
  (E : J ≃o K) (F : K ⥤ C)

/-- The literal successor edge of an ordered diagram. -/
abbrev step {I : Type w''} [PartialOrder I] [SuccOrder I] (G : I ⥤ C) (i : I) :
    G.obj i ⟶ G.obj (Order.succ i) := G.map (homOfLE (Order.le_succ i))

/-- The target index transport from the existing successor to the reindexed one. -/
abbrev targetCast (j : J) : Order.succ (E j) ⟶ E (Order.succ j) :=
  eqToHom (E.map_succ j).symm

/-- Aligning the actual successor target gives the map of the reindexed successor edge. -/
theorem step_map_targetCast (j : J) :
    step F (E j) ≫ F.map (targetCast E j) = step (E.equivalence.functor ⋙ F) j := by
  change F.map (homOfLE (Order.le_succ (E j))) ≫ F.map (targetCast E j) =
    F.map (E.equivalence.functor.map (homOfLE (Order.le_succ j)))
  exact (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))

/-- Transporting the reindexed successor target back recovers the actual successor map. -/
theorem step_map_targetCast_back (j : J) :
    step (E.equivalence.functor ⋙ F) j ≫ F.map (eqToHom (E.map_succ j)) = step F (E j) := by
  change F.map (E.equivalence.functor.map (homOfLE (Order.le_succ j))) ≫
    F.map (eqToHom (E.map_succ j)) = F.map (homOfLE (Order.le_succ (E j)))
  exact (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))

variable {G : J ⥤ C} (h : E.equivalence.functor ⋙ F = G)

/-- A chart at the actual successor target of the original diagram. -/
def successorChart (j : J) : F.obj (Order.succ (E j)) ≅ G.obj (Order.succ j) :=
  F.mapIso (eqToIso (E.map_succ j).symm) ≪≫ (eqToIso h).app (Order.succ j)

/-- The two charts relate the actual successor arrow to the supplied reindexed arrow. -/
def successorStepIso (j : J) : Arrow.mk (step F (E j)) ≅ Arrow.mk (step G j) := by
  refine Arrow.isoMk' _ _ ((eqToIso h).app j) (successorChart E F h j) ?_
  change (eqToHom h).app j ≫ step G j =
    step F (E j) ≫ F.map (targetCast E j) ≫ (eqToHom h).app (Order.succ j)
  have nat := (eqToHom h).naturality (homOfLE (Order.le_succ j))
  exact nat.symm.trans
    ((congrArg (fun m => m ≫ (eqToHom h).app (Order.succ j))
      (step_map_targetCast E F j).symm).trans (Category.assoc _ _ _))

section Comparison

variable {L : Type w''} [PartialOrder L] [SuccOrder L]
  (E' : J ≃o L) (F' : L ⥤ C)
  (η : E.equivalence.functor ⋙ F ⟶ E'.equivalence.functor ⋙ F')

/-- Compare the actual successor vertices using a map on the common reindexed order. -/
def successorComparison (j : J) : F.obj (Order.succ (E j)) ⟶ F'.obj (Order.succ (E' j)) :=
  F.map (targetCast E j) ≫ η.app (Order.succ j) ≫ F'.map (eqToHom (E'.map_succ j))

/-- The comparison square uses the actual successor arrows on both original orders. -/
def successorStepMap (j : J) : Arrow.mk (step F (E j)) ⟶ Arrow.mk (step F' (E' j)) := by
  refine Arrow.homMk' (η.app j) (successorComparison E F E' F' η j) ?_
  let back := F'.map (eqToHom (E'.map_succ j))
  have nat := η.naturality (homOfLE (Order.le_succ j))
  have h₁ : step F (E j) ≫ successorComparison E F E' F' η j =
      step (E.equivalence.functor ⋙ F) j ≫ η.app (Order.succ j) ≫ back :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ η.app (Order.succ j) ≫ back) (step_map_targetCast E F j))
  have h₂ : step (E.equivalence.functor ⋙ F) j ≫ η.app (Order.succ j) ≫ back =
      η.app j ≫ step (E'.equivalence.functor ⋙ F') j ≫ back :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ back) nat).trans (Category.assoc _ _ _))
  exact (h₁.trans (h₂.trans (congrArg (fun m => η.app j ≫ m)
    (step_map_targetCast_back E' F' j)))).symm

end Comparison

end CategoryTheory.OriginalSuccessorReindexing
