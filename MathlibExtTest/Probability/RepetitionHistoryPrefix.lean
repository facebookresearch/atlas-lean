/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RepetitionHistoryPrefix
import Mathlib.Tactic

/-! # Nested outer histories of repeated independent trials

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetition in decision-error reduction. The compatibility theorem for unidentified inner mechanisms is local. -/

namespace RepetitionHistoryPrefixTest
open Polynomial MathlibExt.Probability.RepetitionHistoryPrefix

example : (response 0 0 [false,true] X).eval (1/2) = (7/8:ℝ)^3 := by
  norm_num [response]

end RepetitionHistoryPrefixTest
