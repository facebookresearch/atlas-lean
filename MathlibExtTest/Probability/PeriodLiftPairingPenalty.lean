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

Source: derived here. -/

namespace PeriodLiftPairingPenaltyTest
open Finset

-- In a three-rank period the permutation and corrections give displacements 4, 1, -5.
-- An affine time grid of spacing two pays exactly four per unit squared rank displacement.
example : let j : Fin 3 → ℤ := ![4,2,-3]
    (∑ i : Fin 3,(2*(j i:ℝ)+1-2*(i.val:ℝ))^2) - 3 =
      4*(∑ i : Fin 3,((j i:ℝ)-(i.val:ℝ))^2) := by norm_num [Fin.sum_univ_succ]

end PeriodLiftPairingPenaltyTest
