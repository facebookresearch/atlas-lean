/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CounterfactualBucketNeighborhoodLaw
import Mathlib.Tactic

/-! # Recovering tagged collision neighborhoods from schedule probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan discusses dictionary writes and their collisions. The counterfactual last-write protocol, inverse and limits of tagged measurements are proved here. -/

open MathlibExt.Combinatorics.CounterfactualBucketNeighborhoodLaw
namespace CounterfactualBucketNeighborhoodLawTest
-- If no later writer can collide, every suffix leaves this tagged key resident.
example (D : Finset Bool) : live (fun R ↦ if R = ∅ then 1 else 0) D = 1 := by
  classical
  unfold live; rw [Finset.sum_eq_single ∅]
  · simp
  · intro R _ ne; simp [ne]
  · simp
end CounterfactualBucketNeighborhoodLawTest
