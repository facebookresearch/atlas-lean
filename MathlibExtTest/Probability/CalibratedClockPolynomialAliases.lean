/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CalibratedClockPolynomialAliases
import Mathlib.Tactic

/-! # Identifiability of a finite random walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, pp. 35–37; §4.3.2.1, graph squaring, pp. 105–106. Vadhan describes walk transitions and powers. The unobserved finite clock and sharp probability-law alias criterion are proved here. -/

open MathlibExt.Probability.CalibratedClockPolynomialAliases
namespace CalibratedClockPolynomialAliasesTest
-- The deterministic one-step clock has normalized nonnegative coefficients.
example : Law (Polynomial.X : Polynomial ℝ) := by
  constructor; · intro k; rw [Polynomial.coeff_X]; split_ifs <;> norm_num
  simp
end CalibratedClockPolynomialAliasesTest
