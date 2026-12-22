/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HonestListTicketConcealment
import Mathlib.Tactic

/-! # Least guessing success after honest bounded-list disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, finite sources and atom bounds, pp. 172–174; §6.4, Problem 6.7, p. 206. Vadhan asks about guessing a source with side information. The honest-list restriction, integer optimum and disclosure construction are proved here. -/

open MathlibExt.Probability.HonestListTicketConcealment
namespace HonestListTicketConcealmentTest
-- Four equally populated tickets with two labels require two successful guesses.
example : hides (fun _ : Bool ↦ 2) 2 2 := by rw [threshold]; decide
end HonestListTicketConcealmentTest
