/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Biology.ComputationalBiology.CherryDistributionComplete
import Mathlib.Tactic.NormNum

namespace WantedExt.Biology.ComputationalBiology.CherryDistributionWanted.Test

open Filter Topology ProbabilityTheory
open scoped Nat

/-- Positive nonzero test for `uniformProb_cherryCount_eq`: at `n = 6, k = 2`,
`P[C_6 = 2] = 6 / 7`, and at `n = 6, k = 3`, `P[C_6 = 3] = 1 / 7`. -/
example : uniformProb 6 (· = 2) = 6 / 7 ∧ uniformProb 6 (· = 3) = 1 / 7 := by
  constructor
  · rw [uniformProb_cherryCount_eq 6 2 (by omega) (by omega) (by omega)]
    norm_num [Nat.factorial]
  · rw [uniformProb_cherryCount_eq 6 3 (by omega) (by omega) (by omega)]
    norm_num [Nat.factorial]

/-- Positive nonzero test for `cherryVariance_eq`: at `n = 6`, `Var[C_6] = 6 / 49`. -/
example : cherryVariance 6 = 6 / 49 := by
  rw [cherryVariance_eq 6 (by omega)]
  norm_num

/-- Positive test for `tendsto_uniformProb_normalized_cherryCount` at `x = 0`. -/
example :
    Tendsto (fun n : ℕ =>
        uniformProb n (fun c => ((c : ℝ) - n / 4) / Real.sqrt (n / 16) ≤ 0))
      atTop (𝓝 (cdf (gaussianReal 0 1) 0)) :=
  tendsto_uniformProb_normalized_cherryCount 0

/-- Negative boundary test for `uniformProb_cherryCount_eq`: the hypothesis `2 ≤ k` is essential.
At `n = 4, k = 1`, both `4 ≤ n` and `2 * k ≤ n` hold, yet the RHS formula evaluates to `4` while
`uniformProb 4 (· = 1) ≤ 1` (in fact `0`), so the equality fails. -/
example :
    uniformProb 4 (· = 1) ≠
      ((4 ! * (4 - 2)! * (4 - 4)! * 2 ^ (4 - 2 * 1) : ℕ) : ℝ) /
        ((4 - 2 * 1)! * (2 * 4 - 4)! * 1 ! * (1 - 2)! : ℕ) := by
  have hrhs :
      ((4 ! * (4 - 2)! * (4 - 4)! * 2 ^ (4 - 2 * 1) : ℕ) : ℝ) /
        ((4 - 2 * 1)! * (2 * 4 - 4)! * 1 ! * (1 - 2)! : ℕ) = 4 := by
    norm_num [Nat.factorial]
  rw [hrhs]
  have hle : uniformProb 4 (· = 1) ≤ 1 := by
    unfold uniformProb
    have hcard : Nat.card (classesWith 4 (· = 1)) ≤ Nat.card (TreeClass 4) := by
      have hpos : 0 < Nat.card (TreeClass 4) := by
        rw [MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.nat_card_unrootedBinaryTree 4
          (by omega)]
        exact Nat.doubleFactorial_pos 3
      have : Finite (TreeClass 4) := Nat.finite_of_card_ne_zero hpos.ne'
      have hmono := Nat.card_mono (Set.toFinite (Set.univ : Set (TreeClass 4)))
        (Set.subset_univ (classesWith 4 (· = 1)))
      simpa using hmono
    have hposR : (0 : ℝ) < (Nat.card (TreeClass 4) : ℝ) := by
      rw [MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.nat_card_unrootedBinaryTree 4
        (by omega)]
      exact_mod_cast Nat.doubleFactorial_pos 3
    exact (div_le_one hposR).mpr (by exact_mod_cast hcard)
  linarith

end WantedExt.Biology.ComputationalBiology.CherryDistributionWanted.Test
