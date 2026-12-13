/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedTagCollisionExtremizer
import Mathlib.Tactic

/-! # Invisible tag subsets for two-way mass migrations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, p. 180. Vadhan uses equality of independent outputs to measure collisions. Here an anonymous histogram of their mass values is augmented with one tag on selected labels. -/

namespace BalancedTagCollisionExtremizerTest
open MathlibExt.Probability.BalancedTagCollisionExtremizer

example : blind ({true} : Finset Bool) {false} (fun _ ↦ (1:ℕ)) (fun _ ↦ (2:ℕ)) ∧
    ¬blind ({true} : Finset Bool) {false} id (fun _ ↦ (2:ℕ)) := by
  simp [blind]

end BalancedTagCollisionExtremizerTest
