/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnlabelledUnanimityMinimaxForecast
import Mathlib.Tactic

/-! # Forecasting from unanimity without a panel size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions. The size-blind ternary observation and worst-mean forecasting problem are derived here. -/

namespace UnanimityTest
open MathlibExt.Probability.UnlabelledUnanimityMinimaxForecast

example : risk 2 0 1 0 (-1) = 1/2 ∧ risk 3 0 1 0 (-1) = 1/4 := by norm_num [risk]

end UnanimityTest
