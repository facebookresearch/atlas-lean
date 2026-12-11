/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.DownstreamDisjointness

/-! # Boundary tests for reachability of a finite-state Markov chain -/

@[expose] public section

open ProbabilityTheory ProbabilityTheory.RootReconstruction

-- Distinct states in the two-state zero-rate chain cannot reach one another.
example : (1 : Fin 2) ∉ reachableStates (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  rintro ⟨t, -, ht⟩
  simpa [ctmcTransition, Matrix.one_apply] using ht

-- With two candidate states and communication between every pair, disjointness fails.
example {Q : Matrix (Fin 2) (Fin 2) ℝ} (h : IsRegularDiscrete Q) :
    ¬ (Set.univ : Set (Fin 2)).PairwiseDisjoint (reachableStates Q) := by
  intro hd
  have hs := (pairwiseDisjoint_reachableStates_iff h.2.2 _).mp hd
  exact (by decide : (0 : Fin 2) ≠ 1) (hs (Set.mem_univ 0) (Set.mem_univ 1))
