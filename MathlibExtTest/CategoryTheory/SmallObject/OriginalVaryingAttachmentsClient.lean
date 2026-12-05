/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.OriginalShapes

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.SmallObject.CellularNormalization

universe u v w w' t ν

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {K : J → Type w'} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
  {α : J → Type t} {A B : ∀ j, α j → C} (g : ∀ j a, A j a ⟶ B j a)
  {X Y : C} {f : X ⟶ Y} (outer : TransfiniteCompositionOfShape J f)
  (c : ∀ j, RelativeCellComplex.{ν} (fun _ : K j => g j)
    (outer.F.map (homOfLE (Order.le_succ j))))
  (emptySource : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

attribute [local instance] lexWellFounded flatSuccOrder

example (j : J) (k : K j) :
    (normalizeRelativeCells g outer c emptySource emptyTarget hSource hTarget).incl.app
        (vertex j k) = (c j).incl.app k ≫ outer.incl.app (Order.succ j) :=
  normalizeRelativeCells_endpoint g outer c emptySource emptyTarget hSource hTarget j k

example (j : J) (k : K j) (hk : ¬ IsMax k) :
    (innerAttachment g outer c j k hk).cofan₂ ≍ ((c j).attachCells k hk).cofan₂ :=
  innerAttachment_targetCofan g outer c j k hk
