/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyChaseUniversality

/-!
# Tests for universality of the chase for inclusion dependencies

A map of `(I, ū)` into an instance satisfying the dependencies gives a map of the chase result
with the same tuple `ū`, for finite and for infinite chase sequences.
-/

open Cslib.Databases Cslib.Databases.INDChase

namespace CSLibExtTest.Databases.InclusionDependencyChaseUniversalityTests

variable {S : RelationalSchema} {C V W : Type*} [Nonempty W] {deps : Set (IND S)}
  {I : FDChase.AtomSet S C V}

example (T : S.Instance W) (hT : ∀ σ ∈ deps, σ.HoldsIn T) (g : C ⊕ V → W)
    (hg : ∀ R, ∀ t ∈ I.val R, g ∘ t ∈ T R) {ι : Type*} (ū : ι → C ⊕ V)
    (s : InfiniteChaseSequence deps I) :
    ∃ G : Term S C V → W, G ∘ (Term.input ∘ ū) = g ∘ ū ∧
      ∀ A ∈ s.result, G ∘ A.2 ∈ T A.1 := by
  obtain ⟨G, hG, -, hinf⟩ := exists_map_chase_result T hT g hg
  exact ⟨G, funext fun i => hG (ū i), hinf s⟩

example (T : S.Instance W) (hT : ∀ σ ∈ deps, σ.HoldsIn T) (g : C ⊕ V → W)
    (hg : ∀ R, ∀ t ∈ I.val R, g ∘ t ∈ T R) (s : FiniteChaseSequence deps I) :
    ∃ G : Term S C V → W, ∀ A ∈ s.result, G ∘ A.2 ∈ T A.1 := by
  obtain ⟨G, -, hfin, -⟩ := exists_map_chase_result T hT g hg
  exact ⟨G, hfin s⟩

end CSLibExtTest.Databases.InclusionDependencyChaseUniversalityTests
