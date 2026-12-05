/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMechanismBlocking

open MathlibExt.Combinatorics.Matching.GaleShapley MathlibExt.GameTheory.Matching.StableMechanism

/-- The image form at an abstract market: the blocking receiver is assigned by the proposed
matching `ν` to an improving proposer. -/
example {M W : Type*} [Finite M] {mp : MPrefs M W} {wp : WPrefs M W}
    {μ : PerfectMatching M W} (hμ : IsManOptimalStable mp wp μ) (ν : PerfectMatching M W)
    (gain : ∃ i, (mp i).lt (ν i) (μ i)) :
    ∃ j w, w ∈ ν '' {i | (mp i).lt (ν i) (μ i)} ∧ IsBlockingPair mp wp ν j w := by
  obtain ⟨j, w, -, hw, hb⟩ := exists_blockingPair_of_improvement_mem_image hμ ν gain
  exact ⟨j, w, hw, hb⟩

#print axioms exists_blockingPair_of_improvement_mem_image
#print axioms exists_blockingPair_of_improvement
