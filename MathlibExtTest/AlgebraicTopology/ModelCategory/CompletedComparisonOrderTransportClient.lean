/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonStepTransport
import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonContinuity

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v w wJ

noncomputable section

example {C : Type u} [Category.{v} C] [HasPushouts C]
    {J : Type w} [Category.{wJ} J] {F G : J ⥤ C} (α : F ⟶ G) (d : Cocone F)
    {i j : J} (f : i ⟶ j) :
    (CompletedComparisonStepTransport.arrowIso α d f).hom.left =
        (CompletedComparisonStepTransport.sourceIso α d f).hom ∧
      (CompletedComparisonStepTransport.arrowIso α d f).hom.right = 𝟙 _ :=
  ⟨rfl, rfl⟩

open CompletedComparisonDiagram CompletedComparisonContinuity in
example {C : Type u} [Category.{v} C] [HasPushouts C]
    {O : Type w} [LinearOrder O] [OrderBot O]
    {F G : O ⥤ C} [F.IsWellOrderContinuous] [G.IsWellOrderContinuous]
    (α : F ⟶ G) (d : Cocone F) (j : O) (hj : Order.IsSuccLimit j)
    (s : Cocone ((Set.principalSegIio j).monotone.functor ⋙ diagram α d))
    (k : Set.Iio j) :
    ((Set.principalSegIio j).cocone (diagram α d)).ι.app k ≫
        (prefixIsColimit α d j hj).desc s = s.ι.app k :=
  (prefixIsColimit α d j hj).fac s k
