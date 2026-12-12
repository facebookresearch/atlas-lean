/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstHitCostPrefixOccupations
import Mathlib.Tactic

/-! # Target-set costs of random inspection orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling, p. 24; §2.3.3, first-witness ordering, pp. 29–30. Vadhan uses sampling and the order of witnesses. The expected first-hit cost transform, its inversion and the four-label ambiguity are proved here. -/

open MathlibExt.Probability.FirstHitCostPrefixOccupations
namespace FirstHitCostPrefixOccupationsTest
example : bill 2 (fun _ : Unit ↦ 1) (fun _ k ↦ if k=0 then ∅ else ({0} : Finset ℕ)) ∅=1 := by
  norm_num [bill,Finset.sum_range_succ]
end FirstHitCostPrefixOccupationsTest
