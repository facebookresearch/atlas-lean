/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TwoKeyOmissionCollisionInversion
import Mathlib.Tactic

/-! # Recovering collisions from leave-two-key totals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, pair collisions in a hash table, pp. 66–67; §6.2.1, collision probabilities, pp. 179–181. Vadhan uses pair collisions in hashing and extraction. Inversion from aggregate omission measurements for a nonregular table is proved here. -/

open MathlibExt.Combinatorics.TwoKeyOmissionCollisionInversion
namespace TwoKeyOmissionCollisionInversionTest
-- The diagonal is bookkeeping rather than a single-key reading.
example (w : Bool → Bool → ℝ) : omitTwo w true true = 0 := by simp [omitTwo]
end TwoKeyOmissionCollisionInversionTest
