/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WarpedValueSlopeEvaluation
import Mathlib.Tactic

/-! # Evaluation words on a hidden polynomial clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomial messages evaluated at field elements. Joint recovery from reindexed value and slope symbols is proved here. -/

namespace WarpedValueSlopeEvaluationTest
open MathlibExt.InformationTheory.WarpedValueSlopeEvaluation
example : readout (Polynomial.X^2 : Polynomial ℚ) (Polynomial.X+1) 2 = (9,6) := by
  norm_num [readout,Polynomial.derivative_pow]
end WarpedValueSlopeEvaluationTest
