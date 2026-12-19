/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AntitheticRankPairing
import Mathlib.Tactic

/-! # Antithetic pairing of ranked samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan analyzes empirical averages, not antithetic optimality. The proof here applies the rearrangement inequality to the risk of a one-rank paired estimator. -/

open MathlibExt.Probability.AntitheticRankPairing Finset
namespace AntitheticRankPairingTest
-- Identical increasing profiles have risk eight under matching ranks. Reversal instead
-- makes the estimator constant at the common mean, with zero risk.
private def f : Fin 3 → ℝ := ![0,2,4]
example : risk f f 2 (Equiv.refl _) = 8 ∧ risk f f 2 Fin.revPerm = 0 := by
  norm_num [risk,avg,f,Fin.sum_univ_succ,Fin.revPerm,Fin.rev]
end AntitheticRankPairingTest
