/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.BranchingProcess.ThreeStatePoissonReconstruction
import Mathlib.Tactic.NormNum

/-! # Poisson reconstruction at both endpoints of the channel's admissible interval -/

open Filter ProbabilityTheory.ThreeStateBroadcast WantedExt.Probability
open scoped NNReal Topology

private lemma neg_admissible : Admissible (-(1 / 2 : ℝ)) := admissible_iff.mpr (by norm_num)

-- A mean strictly above four suffices even at the most negative correlation.
example : ∃ L : ℝ, 0 < L ∧ Tendsto
    (fun h ↦ advantage (-(1 / 2 : ℝ)) neg_admissible (poissonOffspring 5) h) atTop (𝓝 L) :=
  threeStatePoisson_reconstruction_above_kestenStigum 5 _ neg_admissible (by norm_num)

private lemma one_admissible : Admissible 1 := admissible_iff.mpr (by norm_num)

example : ∃ L : ℝ, 0 < L ∧ Tendsto
    (fun h ↦ advantage 1 one_admissible (poissonOffspring 2) h) atTop (𝓝 L) :=
  threeStatePoisson_reconstruction_above_kestenStigum 2 1 one_admissible (by norm_num)
