/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnanimousCohortOddsCurve
import Mathlib.Tactic

/-! # Unoriented unanimity cohorts of three lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repeated decisions, pp. 22–23. Vadhan repeats independent decisions. This inverse uses only the retained label composition in three uncalibrated cohorts. -/

namespace UnanimousCohortOddsCurveTest
open MathlibExt.Probability.UnanimousCohortOddsCurve

example : raw (1/3) (1/4) 3 = 7/48 := by norm_num [raw]

end UnanimousCohortOddsCurveTest
