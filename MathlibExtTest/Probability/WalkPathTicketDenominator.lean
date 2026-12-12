/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkPathTicketDenominator
import Mathlib.Tactic

/-! # Exact uniform seed denominator for vertex paths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite graph transition rows, pp. 35–36; §2.5, Problem 2.2, p. 41. Vadhan relates walk probabilities to transition multiplicities and asks about uniform integer draws. The fixed-horizon path denominator is proved here. -/

open MathlibExt.Probability.WalkPathTicketDenominator
namespace WalkPathTicketDenominatorTest
-- Parallel choices multiply along a two-step vertex trajectory.
example : tickets (fun _ _ : Unit ↦ 3) 2 () (fun _ ↦ ())=9 := by decide +kernel
end WalkPathTicketDenominatorTest
