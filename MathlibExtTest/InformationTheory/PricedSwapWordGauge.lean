/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PricedSwapWordGauge
import Mathlib.Tactic

/-! # Transposition bills with hidden site prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing sites. The priced transposition experiment and its remaining ambiguity are derived here. -/

namespace PricedSwapWordGaugeTest
open MathlibExt.InformationTheory.PricedSwapWordGauge

example : readings id id (fun k : Bool ↦ if k then -2 else 3) false true = (0,5) := by
  norm_num [readings,Fintype.sum_bool]

end PricedSwapWordGaugeTest
