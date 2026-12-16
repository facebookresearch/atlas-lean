/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.LinearBirthDeathPaths

/-! Tests for the path events and Markov products of the linear birth–death process, and for the
backward equation module: a constant path passes through its own value; a path never passes
through lists of the wrong length; the splits of `[1]` are `([0], [1])` and `([1], [0])`; from
no individuals the Markov product is `1` along zero values and `0` otherwise; at `t = 0` the
transition probabilities are `δ`; and the generator of the process with `b = 2`, `d = 1` at
`n = 3` is `6` towards `4`, `3` towards `2` and `-9` on the diagonal. -/

open MathlibExt.Probability.LinearBirthDeath

namespace MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathPaths

-- A constant path passes through its value at every time.
example : PathEvent (fun _ ↦ 3) 0 [1, 2] [3, 3] := by
  simp [PathEvent]

-- Lists of different lengths give no event.
example (X : ℝ → ℕ) : ¬ PathEvent X 0 [1] [] := by
  simp [PathEvent]

-- The splits of `[1]`.
example : listSplits [1] = {([0], [1]), ([1], [0])} := by
  decide

-- From no individuals, the Markov product is `1` along zero values and `0` otherwise.
example (b d : ℝ) : pathProb b d 0 [1, 2] [0, 0] = 1 ∧ pathProb b d 0 [1] [1] = 0 := by
  rw [pathProb_zero_left, pathProb_zero_left]
  simp

-- At time `0` the transition probabilities are `δ`.
example (b d : ℝ) : transitionProb b d 0 3 3 = 1 ∧ transitionProb b d 0 3 2 = 0 := by
  simp [transitionProb_zero_time]

-- The generator at `n = 3` for `b = 2`, `d = 1`: rates `b n = 6` up, `d n = 3` down and
-- `-(b + d) n = -9` on the diagonal.
example : HasDerivAt (fun t ↦ transitionProb 2 1 t 3 4) 6 0 ∧
    HasDerivAt (fun t ↦ transitionProb 2 1 t 3 2) 3 0 ∧
    HasDerivAt (fun t ↦ transitionProb 2 1 t 3 3) (-9) 0 := by
  have h4 := hasDerivAt_transitionProb_zero_time (b := 2) (d := 1) (by norm_num) (by norm_num) 3 4
  have h2 := hasDerivAt_transitionProb_zero_time (b := 2) (d := 1) (by norm_num) (by norm_num) 3 2
  have h3 := hasDerivAt_transitionProb_zero_time (b := 2) (d := 1) (by norm_num) (by norm_num) 3 3
  norm_num at h4 h2 h3
  exact ⟨h4, h2, h3⟩

-- The branching property from `1 + 1` individuals along one observation.
example (b d t : ℝ) (k : ℕ) :
    pathProb b d 2 [t] [k] =
      ∑ p ∈ listSplits [k], pathProb b d 1 [t] p.1 * pathProb b d 1 [t] p.2 :=
  pathProb_add b d 1 1 [t] [k]

end MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathPaths
