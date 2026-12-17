/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.LiftingCriterion

/-!
# Tests for the lifting criterion

These examples use both directions of the lifting criterion for an abstract covering map.
-/

@[expose] public section

namespace MathlibExtTest.Topology.Covering.LiftingCriterion

variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E → X}

-- A map from a simply connected, locally path-connected space lifts through every covering.
example [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (hp : IsCoveringMap p)
    (f : C(A, X)) {a₀ : A} {e₀ : E} (he : p e₀ = f a₀) :
    ∃ F : C(A, E), F a₀ = e₀ ∧ p ∘ F = f :=
  (hp.exists_lift_iff_range_map_le he).2 <| by
    rintro _ ⟨γ, rfl⟩
    rw [Subsingleton.elim γ 1, map_one]
    exact one_mem _

-- The identity of the total space lifts the covering map itself, so every loop class of the
-- total space maps into `p_* π₁(E, e₀)`.
example (hp : IsCoveringMap p) (e₀ : E) :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e₀).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e₀ = p e₀)).range :=
  hp.range_map_le_of_lift rfl (F := ContinuousMap.id E) rfl rfl

end MathlibExtTest.Topology.Covering.LiftingCriterion
