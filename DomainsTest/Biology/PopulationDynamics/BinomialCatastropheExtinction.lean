/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BinomialCatastropheExtinction
import Mathlib.Tactic.NormNum

@[expose] public section

open BinomialCatastrophe

/-- At birth rate `1/32` and survival probability `1/2` the subcritical hypothesis holds,
and the published expression, with its parameters unexpanded, is below the actual mean.

Sources: Duque et al., J. Stat. Mech. (2023) 103501, Theorem 2.3(i),
https://doi.org/10.1088/1742-5468/acf8bc (expression); comparison derived here. -/
example : let l : ℝ := 1 / 32; let p : ℝ := 1 / 2
    p < 2 / (l + 2) ∧
      ENNReal.ofReal (((l * p + 1) * (l * p + 2)) / (l * p ^ 2 * (l + 1)) *
        Real.log (((1 - p) * (l * p + 2)) / ((1 - p) * (l * p + 2) - l * p ^ 2 * (l + 1)))) <
        meanExtinctionTime := by
  dsimp only
  constructor
  · norm_num
  · convert logarithmic_expression_lt_meanExtinctionTime using 1
    norm_num

/-- With two living colonies and first unit clock draw one, the first holding time is
`1 / (2 (1 + 1/32)) = 16/33`, independently of the sampled successor map.

Sources: first-event clock for Duque et al., arXiv:2302.02826v4, §2.3. -/
example (f : List ℕ → List ℕ) :
    stoppedTime 1 [1, 1] (fun _ => (f, 1)) = ENNReal.ofReal (16 / 33) := by
  norm_num [stoppedTime, hold]

/-- A founder whose first collapse leaves no daughter hits the empty configuration at that
first event. With unit clock draw one, the elapsed time is `32/33`, not zero or infinity.

Sources: one-event boundary case derived from Duque et al., arXiv:2302.02826v4, §2.3. -/
example : binaryExtinctionTime (fun _ => (fun _ => [], 1)) = ENNReal.ofReal (32 / 33) := by
  unfold binaryExtinctionTime
  apply le_antisymm
  · refine (iInf_le _ 1).trans_eq ?_
    norm_num [ProbabilityTheory.ctmcJumpChain, stoppedTime, hold]
  · refine le_iInf fun n => ?_
    cases n with
    | zero => simp [ProbabilityTheory.ctmcJumpChain]
    | succ n => cases n <;> norm_num [ProbabilityTheory.ctmcJumpChain, stoppedTime, hold]
