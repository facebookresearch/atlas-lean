/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExchangeableTranscriptQueryLaw
import Mathlib.Tactic

/-! # Testing exchangeable inputs with distinct adaptive probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p. 214. Vadhan treats bounded-query oracle averages and computational tests. The finite exchangeable transcript law below describes a query-limited model, not a computational pseudorandomness theorem. -/

open MathlibExt.Probability.ExchangeableTranscriptQueryLaw Finset
namespace ExchangeableTranscriptQueryLawTest
-- On a population of four with exactly two ones, any ordered pair of distinct sites
-- has mixed transcript mass 2/6 for a prescribed order, versus 1/6 for two ones.
private noncomputable def w (n : ℕ) : ℝ := if n=2 then 1/6 else 0
example (p : Fin 2 ↪ Fin 4) : prob w p {0} = 1/3 ∧ prob w p univ = 1/6 := by
  rw [leaf,leaf]; norm_num [w,sum_range_succ,Nat.choose]
end ExchangeableTranscriptQueryLawTest
