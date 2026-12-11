/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ClassInvariantBitRounding
import Mathlib.Tactic

/-! # Deterministic bit extraction under class symmetry

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. Vadhan defines deterministic extraction for a class of sources and gives biased-coin context. The exact minimax error for arbitrary class-constant laws and compulsory binary output is derived here. -/

open MathlibExt.Probability.ClassInvariantBitRounding
namespace ClassInvariantBitRoundingTest
-- Fairness on an even class of size four, and the unavoidable 1/6 bias on a class of
-- size three. An always-zero rule on that second class instead has error 1/2.
example : bias 2 4 = 0 ∧ bias 1 3 = 1/6 ∧ bias 0 3 = 1/2 := by norm_num [bias]
example (k : ℕ) : (1:ℝ)/6 ≤ bias k 3 := by have h := (parity 3 (by decide) k).2; norm_num at h; exact h
end ClassInvariantBitRoundingTest
