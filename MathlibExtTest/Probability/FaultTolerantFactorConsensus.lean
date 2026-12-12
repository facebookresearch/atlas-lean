/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FaultTolerantFactorConsensus
import Mathlib.Tactic

/-! # Sharp factor consensus under faulty interval reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(1), p. 45; §2.3.2, multiplicative approximation, pp. 27–29. Vadhan asks about multiplicative approximation guarantees. The faulty-interval model and its sharp symmetric multiplicative center are proved here. -/

open MathlibExt.Probability.FaultTolerantFactorConsensus
namespace FaultTolerantFactorConsensusTest
-- A boundary shared by two closed intervals receives both supports.
example : fits (fun i : Bool ↦ if i then 2 else 1) (fun i ↦ if i then 4 else 2) 2 2 := by
  have full : Finset.univ.filter (fun i : Bool ↦ (if i then (2:ℝ) else 1)≤2 ∧
      2≤(if i then (4:ℝ) else 2))=Finset.univ := by ext i; cases i <;> norm_num
  change 2 ≤ (Finset.univ.filter _).card; rw [full]; decide
end FaultTolerantFactorConsensusTest
