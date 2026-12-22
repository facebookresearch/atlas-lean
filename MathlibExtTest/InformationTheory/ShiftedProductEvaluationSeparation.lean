/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ShiftedProductEvaluationSeparation
import Mathlib.Tactic

/-! # Multiplicative windows in polynomial evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4, p. 14; §5.1, evaluation words and Proposition 5.15, pp. 139–140. Vadhan uses polynomial root bounds and univariate evaluation codes. Products of translated values and their exact separation degree are proved here. -/

open MathlibExt.InformationTheory.ShiftedProductEvaluationSeparation
namespace ShiftedProductEvaluationSeparationTest
-- One translated linear message reads its shifted input.
example : (window (Polynomial.X : Polynomial ℚ) [2]).eval 3=5 := by norm_num [window]
end ShiftedProductEvaluationSeparationTest
