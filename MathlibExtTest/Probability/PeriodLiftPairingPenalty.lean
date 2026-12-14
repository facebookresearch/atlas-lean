/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PeriodLiftPairingPenalty
import Mathlib.Tactic

/-! # Squared displacement for periodic rank couplings with compensating turn slips

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan models shared-seed sampling over a finite roster. The coercive periodic matching bound for a uniform rank is local. -/

namespace PeriodLiftPairingPenaltyTest
open Finset

-- In a three-rank period the permutation and corrections give displacements 4, 1, -5.
-- An affine time grid of spacing two pays exactly four per unit squared rank displacement.
example : let j : Fin 3 → ℤ := ![4,2,-3]
    (∑ i : Fin 3,(2*(j i:ℝ)+1-2*(i.val:ℝ))^2) - 3 =
      4*(∑ i : Fin 3,((j i:ℝ)-(i.val:ℝ))^2) := by norm_num [Fin.sum_univ_succ]

end PeriodLiftPairingPenaltyTest
