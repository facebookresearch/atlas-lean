/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PricedParityBlockRepair
import Mathlib.Tactic

/-! # Minimum-price correction of disjoint parity blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5, pp. 161–162. Vadhan asks about decoding codes defined by parity checks on an expanding graph. This exact soft-cost optimization is for disjoint checks, not overlapping LDPC neighborhoods. -/

open MathlibExt.InformationTheory.PricedParityBlockRepair Finset
namespace PricedParityBlockRepairTest
-- In a single failed binary check with two available positions, exactly the singleton
-- edits are feasible. Flipping both paid positions leaves the parity unchanged.
example : legal (fun _ : Unit ↦ (univ : Finset Bool)) (fun _ ↦ true) (fun _ ↦ {false}) ∧
    ¬ legal (fun _ : Unit ↦ (univ : Finset Bool)) (fun _ ↦ true) (fun _ ↦ univ) := by
  simp [legal]
end PricedParityBlockRepairTest
