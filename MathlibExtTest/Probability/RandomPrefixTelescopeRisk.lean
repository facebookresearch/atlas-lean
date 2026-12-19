/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomPrefixTelescopeRisk
import Mathlib.Tactic

/-! # Second moments for unbiased prefix truncation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan studies oracle averages and variance bounds. The random-prefix estimator, dependent inclusion indicators and exact second moment are derived here. -/

open MathlibExt.Probability.RandomPrefixTelescopeRisk Finset
namespace RandomPrefixTelescopeRiskTest
-- Both increments are either included together or omitted together. Their opposite signs
-- cancel exactly, whereas two independent inclusion indicators would give positive risk.
private def L (s : Bool) : ℕ := if s then 2 else 0
private noncomputable def p (_ : Bool) : ℝ := 1/2
private def d : Fin 2 → ℝ := ![3,-3]
example : score p L d true = 0 ∧ score p L d false = 0 := by
  norm_num [score,survive,p,L,d,Fin.sum_univ_succ,Fintype.sum_bool]
end RandomPrefixTelescopeRiskTest
