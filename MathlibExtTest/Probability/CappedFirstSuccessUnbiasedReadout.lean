/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout
import Mathlib.Tactic

/-! # Unbiased scores from finite first-success transcripts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, one-sided error and repetitions, pp. 19–23. Vadhan uses independent repetition to reduce one-sided error. The inverse problem for payments on the stopped transcript is proved here. -/

open MathlibExt.Probability.CappedFirstSuccessUnbiasedReadout
namespace CappedFirstSuccessUnbiasedReadoutTest
-- Two allowed reads and a unit payment only on timeout have expectation q squared.
example (q : ℝ) : (payment 2 (fun i ↦ if i=2 then 1 else 0)).eval q=q^2 := by
  simp [payment]; ring
end CappedFirstSuccessUnbiasedReadoutTest
