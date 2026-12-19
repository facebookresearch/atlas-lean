/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticFeedbackBypassTwins
import Mathlib.Tactic

/-! # Quadratic evaluations with an uncalibrated bypass

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes a polynomial by point evaluations. The feedback and bypass model and its exact twin ambiguity are derived here. -/

namespace QuadraticFeedbackBypassTwinsTest
open MathlibExt.InformationTheory.QuadraticFeedbackBypassTwins

example : feed 1 2 0 1 2 = feed 1 2 4 (-7) 2 := by norm_num [feed]

end QuadraticFeedbackBypassTwinsTest
