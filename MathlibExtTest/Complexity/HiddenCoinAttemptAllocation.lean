/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenCoinAttemptAllocation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {J : Type*} [Fintype J] (p x : J → ℝ) (nn : ∀ j, 0 ≤ p j) (one : (∑ j, p j) = 1)
    (unit : ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    (∑ j, p j * x j) ≤ (∑ j, p j * x j ^ (k + 1)) / (∑ j, p j * x j ^ k) := by
  have mono := (hidden_coin_attempt_allocation (fun _ : Unit => p) (fun _ : Unit => x)
    (fun _ => nn) (fun _ => one) (fun _ => unit)).1 () (show 0 ≤ k from Nat.zero_le _)
  simpa [one] using mono
