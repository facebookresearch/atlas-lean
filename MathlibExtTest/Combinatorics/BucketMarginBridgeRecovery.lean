/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BucketMarginBridgeRecovery
import Mathlib.Tactic

/-! # Recoverable keys in two bucket-sum tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan treats collision avoidance and asks about signed stream counters. Recovering an individual additive edge weight from observed bucket sums is a different deterministic question derived here. -/

open MathlibExt.Combinatorics.BucketMarginBridgeRecovery Finset
namespace BucketMarginBridgeRecoveryTest
-- Two parallel keys go from false to true. A signed perturbation by +3 and -3 changes
-- either key while preserving every margin. One margin cannot identify a single key.
private def z (i : Bool) : ℝ := if i then 3 else -3
example : ∀ i : Bool, margin (fun _ ↦ false) (fun _ ↦ true) z i = 0 := by
  intro i; cases i <;> norm_num [margin,z,Fintype.sum_bool]
-- The same parallel keys: forward on `false`, back on `true`. The closed route uses key `false`
-- once, so the weight of that key is not determined by the margins.
private def tl (_ : Bool) : Bool := false
private def hd (_ : Bool) : Bool := true
example (w : Bool → ℝ) :
    ∃ w' : Bool → ℝ, margin tl hd w' = margin tl hd w ∧ w' false ≠ w false := by
  have r : Route tl hd false false _ :=
    Route.reverse true (Route.forward false Route.start rfl) rfl
  exact obstruct tl hd false _ false r (by norm_num) w
end BucketMarginBridgeRecoveryTest
