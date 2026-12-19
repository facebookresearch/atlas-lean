/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtremaTicketMeanPartition
import Mathlib.Tactic

/-! # Partition-valued mean gaps behind extrema tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. At every cutoff this model takes both extreme outcomes of two independent but not necessarily identical sources. -/

namespace ExtremaTicketMeanPartitionTest
open MathlibExt.Probability.ExtremaTicketMeanPartition

example : ticket (1/5) (2/5) = ticket (2/5) (1/5) ∧
    ticket (1/5) (2/5) ≠ ticket (1/4) (7/20) := by norm_num [ticket]

end ExtremaTicketMeanPartitionTest
