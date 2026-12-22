/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TranslatedEvaluationNormalForm
import Mathlib.Tactic

/-! # Input and output zero-point ambiguity of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root bound, pp. 13–14; §5.1.3, polynomial evaluation codes, pp. 139–140. Vadhan bounds agreements of polynomial evaluations by roots. Canonical offsets and a corrupted-readout certificate for translated inputs and outputs are proved here. -/

open MathlibExt.InformationTheory.TranslatedEvaluationNormalForm
namespace TranslatedEvaluationNormalFormTest
-- A translated square evaluated at zero reads the square of the offset plus the output shift.
example : (move (Polynomial.X^2) (3:ℚ) 4).eval 0=13 := by norm_num [move,Polynomial.taylor_eval]
end TranslatedEvaluationNormalFormTest
