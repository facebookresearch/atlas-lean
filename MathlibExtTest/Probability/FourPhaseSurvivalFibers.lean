/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourPhaseSurvivalFibers
import Mathlib.Tactic

/-! # Periodic failures with a hidden starting phase

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan studies independent repeated decisions and samples. The four-phase survival experiment and its inverse fibers are proved here. -/

open MathlibExt.Probability.FourPhaseSurvivalFibers
namespace FourPhaseSurvivalFibersTest
example : pooled 1 0 1 0 2=0 := by norm_num [pooled,run]
end FourPhaseSurvivalFibersTest
