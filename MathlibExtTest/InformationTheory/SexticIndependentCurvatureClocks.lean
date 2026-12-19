/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SexticIndependentCurvatureClocks
import Mathlib.Tactic

/-! # Independent stride calibration from normalized curvature

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups neighboring evaluations. The readers here measure normalized second differences at independently uncalibrated widths. -/

namespace SexticIndependentCurvatureClocksTest
open MathlibExt.InformationTheory.SexticIndependentCurvatureClocks

example : bend 0 1 1 0 = 4 ∧ bend 0 1 2 0 = 34 := by norm_num [bend]

end SexticIndependentCurvatureClocksTest
