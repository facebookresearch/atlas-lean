/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClockContactTicketPrice
import Mathlib.Tactic

/-! # Exact ticket cost of a tangentially calibrated observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan studies walks sampled over successive steps. The integral calibration price for random clock schedules is local. -/

namespace ClockContactTicketPriceTest
open Polynomial

-- For b=2 and k=1 the eighteen-ticket schedules are 1+13X²+4X⁴ and 6X+12X³.
example : (1+13*X^2+4*X^4 : ℚ[X])-(6*X+12*X^3)=(1-X)^2*(1-2*X)^2 := by ring

end ClockContactTicketPriceTest
