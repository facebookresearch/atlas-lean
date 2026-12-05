/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.OriginalSuccessorReindexing
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

/-!
# Reindex an original relative cell complex

An order isomorphism reindexes the existing transfinite composition. At each
nonmaximal stage the chosen attachment is transported along the exact
successor-target isomorphism. No cofan or generator index is reselected.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open OriginalSuccessorReindexing (successorStepIso targetCast)

namespace HomotopicalAlgebra.RelativeCellComplex.OriginalOrderReindexing

universe u v w w' t ν

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {K : Type w'} [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
  {I : Type t} {A B : I → C} {g : ∀ i, A i ⟶ B i}
  {X Y : C} {f : X ⟶ Y} (r : RelativeCellComplex.{ν} (fun _ : K => g) f)
  (E : J ≃o K)

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [OrderBot K] [SuccOrder K] [WellFoundedLT K] in
/-- A genuine source stage is sent to a genuine stage in the original order. -/
theorem notMax (j : J) (hj : ¬ IsMax j) : ¬ IsMax (E j) := fun h => hj (E.isMax_apply.mp h)

/-- The actual relative history on the new order, with the original whole arrow. -/
def reindex : RelativeCellComplex.{ν} (fun _ : J => g) f where
  toTransfiniteCompositionOfShape := r.toTransfiniteCompositionOfShape.ofOrderIso E
  attachCells j hj :=
    (r.attachCells (E j) (notMax E j hj)).ofArrowIso (successorStepIso E r.F rfl j)

/-- The full diagram is the literal restriction along the given order isomorphism. -/
theorem diagram : (reindex r E).F = E.equivalence.functor ⋙ r.F := rfl

/-- Each whole endpoint leg remains the original leg at the matched vertex. -/
theorem endpointLeg (j : J) : (reindex r E).incl.app j = r.incl.app (E j) := rfl

/-- The bottom leg includes the actual inverse of the bottom-index equality. -/
theorem bottomLeg : (reindex r E).isoBot.inv =
    r.isoBot.inv ≫ r.F.map (eqToHom (E.map_bot).symm) := rfl

/-- Reindexing retains the chosen source cofan with all of its injections. -/
theorem sourceCofan (j : J) (hj : ¬ IsMax j) :
    ((reindex r E).attachCells j hj).cofan₁ = (r.attachCells (E j) (notMax E j hj)).cofan₁ :=
  rfl

/-- Reindexing retains the chosen target cofan with all of its injections. -/
theorem targetCofan (j : J) (hj : ¬ IsMax j) :
    ((reindex r E).attachCells j hj).cofan₂ = (r.attachCells (E j) (notMax E j hj)).cofan₂ :=
  rfl

/-- Before any endpoint leg, the new cell is the original cell followed by the index cast. -/
theorem characteristic (j : J) (hj : ¬ IsMax j)
    (i : (r.attachCells (E j) (notMax E j hj)).ι) :
    ((reindex r E).attachCells j hj).cell i =
      (r.attachCells (E j) (notMax E j hj)).cell i ≫ r.F.map (targetCast E j) := by
  let a := r.attachCells (E j) (notMax E j hj)
  let castTarget := r.F.map (targetCast E j)
  change a.cofan₂.inj i ≫ (a.g₂ ≫ castTarget ≫ 𝟙 _) = (a.cofan₂.inj i ≫ a.g₂) ≫ castTarget
  rw [Category.comp_id, Category.assoc]

end HomotopicalAlgebra.RelativeCellComplex.OriginalOrderReindexing
