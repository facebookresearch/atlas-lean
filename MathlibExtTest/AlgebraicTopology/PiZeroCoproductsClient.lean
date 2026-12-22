/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.PiZeroCoproducts

/-!
# Client: connected components of a binary coproduct of simplicial sets

Both summand inclusions are injective on connected components with complementary ranges, with
no connectedness hypothesis, and the induced cofan is a coproduct.
-/

open CategoryTheory Limits

namespace PiZeroCoproductsClient

open SSet

variable (A B : SSet.{0})

example : PreservesColimitsOfShape (Discrete WalkingPair) π₀Functor.{0} := inferInstance

noncomputable example :
    IsColimit (BinaryCofan.mk (π₀Functor.map (coprod.inl : A ⟶ A ⨿ B))
      (π₀Functor.map (coprod.inr : B ⟶ A ⨿ B))) :=
  π₀CoprodIsColimit A B

example : Function.Injective (mapπ₀ (coprod.inl : A ⟶ A ⨿ B)) := mapπ₀_coprod_inl_injective A B

example : Function.Injective (mapπ₀ (coprod.inr : B ⟶ A ⨿ B)) := mapπ₀_coprod_inr_injective A B

example : IsCompl (Set.range (mapπ₀ (coprod.inl : A ⟶ A ⨿ B)))
    (Set.range (mapπ₀ (coprod.inr : B ⟶ A ⨿ B))) :=
  isCompl_range_mapπ₀_coprod A B

/-- Every component of the coproduct is the image of a component of a summand. -/
example (c : π₀ (A ⨿ B)) :
    (∃ a, mapπ₀ (coprod.inl : A ⟶ A ⨿ B) a = c) ∨ ∃ b, mapπ₀ (coprod.inr : B ⟶ A ⨿ B) b = c := by
  have h := (isCompl_range_mapπ₀_coprod A B).sup_eq_top
  have hc : c ∈ Set.range (mapπ₀ (coprod.inl : A ⟶ A ⨿ B)) ∪
      Set.range (mapπ₀ (coprod.inr : B ⟶ A ⨿ B)) := by
    rw [h]
    trivial
  exact hc

end PiZeroCoproductsClient
