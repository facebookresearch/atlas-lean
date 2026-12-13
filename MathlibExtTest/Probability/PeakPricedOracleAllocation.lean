/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PeakPricedOracleAllocation
import Mathlib.Tactic

/-! # Concentration charges on oracle effort

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. The allocation here also charges for concentrating too much sampling probability on one stratum. -/

namespace PeakPricedOracleAllocationTest
open MathlibExt.Probability.PeakPricedOracleAllocation

example : bill (fun b : Bool ↦ if b then 3 else 1) (fun b ↦ if b then 2 else 1) (5/4) 2 = 8 := by
  norm_num [bill, Fintype.sum_bool]

end PeakPricedOracleAllocationTest
