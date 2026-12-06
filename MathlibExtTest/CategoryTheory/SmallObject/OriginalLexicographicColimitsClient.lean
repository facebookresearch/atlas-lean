/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.LexicographicColimits

open CategoryTheory CategoryTheory.Limits CategoryTheory.SmallObject.CellularNormalization

universe u v w w'

noncomputable section

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {K : J → Type w'} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
  (F : J ⥤ C) (c : ∀ j, TransfiniteCompositionOfShape (K j)
    (F.map (homOfLE (Order.le_succ j))))
  {Y : C} (ι : F ⟶ (Functor.const J).obj Y)

example (hι : IsColimit (Cocone.mk Y ι)) : IsColimit (Cocone.mk Y (endpoint F c ι)) :=
  endpointIsColimit F c ι hι

example (j : J) (k : K j) :
    innerRoot F c j k ≫ (endpoint F c ι).app (vertex j k) = ι.app j :=
  innerRoot_endpoint_leg F c ι j k

example [F.IsWellOrderContinuous] : (diagram F c).IsWellOrderContinuous :=
  diagramIsWellOrderContinuous F c
