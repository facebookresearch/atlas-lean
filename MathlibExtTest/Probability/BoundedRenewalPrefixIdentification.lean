/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedRenewalPrefixIdentification
import Mathlib.Tactic

/-! # Finite-prefix identification of thinned bounded renewal gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.17, p. 93. Vadhan studies the chance of a walk avoiding a set. The stopped-sum observations and identification of the primitive law and retention probability are local. -/

namespace BoundedRenewalPrefixIdentificationTest
open Polynomial MathlibExt.Probability.BoundedRenewalPrefixIdentification

example (p : ℝ) (G : ℝ[X])
    (h : fits 1 p G X) : p = 1 ∧ G = X := by
  have a : fits 1 1 X (X : ℝ[X]) := by
    refine ⟨by norm_num, le_rfl, by simp, by simp, by simp, ?_, ?_⟩
    · intro k; simp [coeff_X]; split <;> norm_num
    · simp
  exact identify h a

end BoundedRenewalPrefixIdentificationTest
