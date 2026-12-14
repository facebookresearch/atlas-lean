/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FreeGeneratingSetCard

/-- A free generating set of the free group on `α` has the cardinality of `α`. -/
example {α : Type} (S : Set (FreeGroup α))
    (hS : ∀ (G : Type) [Group G] (f : S → G), ∃! φ : FreeGroup α →* G, ∀ s : S, φ s = f s) :
    Cardinal.mk S = Cardinal.mk (Set.range (FreeGroup.of : α → FreeGroup α)) := by
  refine FreeGroupBasis.mk_eq_of_uniqueLift S _ hS fun G _ f => ?_
  refine ⟨FreeGroup.lift (fun a => f ⟨FreeGroup.of a, a, rfl⟩), fun s => ?_, fun φ hφ => ?_⟩
  · obtain ⟨_, a, rfl⟩ := s
    simp
  · ext a
    simpa using hφ ⟨FreeGroup.of a, a, rfl⟩
