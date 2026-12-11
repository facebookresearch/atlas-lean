/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SeparateBinaryDisclosureBalance
import Mathlib.Tactic

/-! # Exact fairness against separate binary disclosures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares joint laws to a public reference marginal times uniform. This ticket problem imposes two separate independence constraints, not independence from the pair of labels. -/

open MathlibExt.Probability.SeparateBinaryDisclosureBalance
namespace SeparateBinaryDisclosureBalanceTest
-- One ticket in each joint cell makes fairness given both labels impossible. Taking
-- unequal labels as the one-set nevertheless makes each individual disclosure fair.
private def k (i j : Bool) : ℕ := if i=j then 0 else 1
example : fair (fun _ _ ↦ 1) k := by
  constructor <;> intro i <;> cases i <;> decide +kernel
end SeparateBinaryDisclosureBalanceTest
