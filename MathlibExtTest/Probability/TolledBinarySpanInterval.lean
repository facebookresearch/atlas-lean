/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TolledBinarySpanInterval
import Mathlib.Tactic

/-! # Endpoint tolls on binary statistical distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance as an event-probability discrepancy. The tolled pairwise observation and its attainable binary-law span interval are derived here. -/

namespace TolledBinarySpanIntervalTest
open MathlibExt.Probability.TolledBinarySpanInterval

example : bill (1/4) (3/4) (1/8) (1/8)=3/4 := by norm_num [bill]

end TolledBinarySpanIntervalTest
