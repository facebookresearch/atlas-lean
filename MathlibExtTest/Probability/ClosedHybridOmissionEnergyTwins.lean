/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClosedHybridOmissionEnergyTwins
import Mathlib.Tactic

/-! # Omission-energy readouts of a closed hybrid loop

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, hybrid telescoping sum, p. 226. Vadhan telescopes changes in a test along hybrid distributions. The closed even loop, single-checkpoint energy and its full ambiguity classification are derived here. -/

namespace ClosedHybridOmissionEnergyTwinsTest
open MathlibExt.Probability.ClosedHybridOmissionEnergyTwins

example : (audit 2 (fun i ↦ if i=0 then 1 else -1) (fun i ↦ if i=0 then 2 else -2) 0).2.1=14 := by
  norm_num [audit,Finset.sum_range_succ]

end ClosedHybridOmissionEnergyTwinsTest
