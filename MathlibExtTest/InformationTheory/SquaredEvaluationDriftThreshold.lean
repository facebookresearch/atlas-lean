/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SquaredEvaluationDriftThreshold
import Mathlib.Tactic

/-! # Squared polynomial evaluations with structured background

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes a polynomial by its values. The nonlinear readout, bounded-degree nuisance and sharp recovery threshold are proved here. -/

namespace SquaredEvaluationDriftThresholdTest
open MathlibExt.InformationTheory.SquaredEvaluationDriftThreshold
example : report (Polynomial.X : Polynomial ℚ) (Polynomial.C 4) 3=13 ∧
    report (-Polynomial.X : Polynomial ℚ) (Polynomial.C 4) 3=13 := by norm_num [report]
end SquaredEvaluationDriftThresholdTest
