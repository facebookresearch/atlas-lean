/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SubsetSumsProgressionsCounterexample
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.SubsetSumsProgressionsCompletenessErdosProblem253Wanted

example : ¬ subsetSumsInAllProgressionsImpliesComplete :=
  subsetSumsInAllProgressionsImpliesComplete_refuted

-- The empty sum is still allowed, even for a sequence of positive terms.
example (a : ℕ → ℕ) : 0 ∈ subsetSums a := ⟨∅, by simp⟩

-- Two distinct indices contribute independently.
example : 10 ∈ subsetSums (fun i => 2 * i + 3) := by
  refine ⟨{0, 2}, ?_⟩
  norm_num [Finset.sum_pair]
