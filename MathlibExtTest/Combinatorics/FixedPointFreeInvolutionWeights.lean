/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights

/-! # Empty and four-letter involution enumerators -/

open MetaMathlibExt

example : (Finset.univ.filter (IsRCyclePerm 2 0)).card = 1 ∧
    rCycleStirlingEulerian 2 0 0 = 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
example : (Finset.univ.filter (IsRCyclePerm 2 4)).card = 3 ∧
    rCycleStirlingEulerian 2 4 2 = 3 := by decide

example : ∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 (2 * 0)),
    (2 : ℚ) ^ excedanceCount (2 * 0) σ * (3 : ℚ) ^ cycleQuotientCount σ = 1 := by
  rw [fixedPointFreeInvolution_excedance_cycle_sum (R := ℚ) 2 3 0]
  norm_num [Nat.factorial, Algebra.smul_def]

example : ∑ σ ∈ Finset.univ.filter (IsRCyclePerm 2 (2 * 2)),
    (2 : ℚ) ^ excedanceCount (2 * 2) σ * (3 : ℚ) ^ cycleQuotientCount σ = 108 := by
  rw [fixedPointFreeInvolution_excedance_cycle_sum (R := ℚ) 2 3 2]
  norm_num [Nat.factorial, Algebra.smul_def]
