/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SelfNormalizedBinarySampleBias
import Mathlib.Tactic

/-! # Bias of self-normalized binary sample means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan samples a plain mean. Here the numerator and denominator are estimated on the same binary sample, so an unbiased raw proportion does not generally give an unbiased ratio. -/

open MathlibExt.Probability.SelfNormalizedBinarySampleBias
namespace SelfNormalizedBinarySampleBiasTest
-- For one fair bit and success weight three, the normalized sample is still zero or
-- one. Its average is one half, not the three-quarters population target.
example : ratio 3 1 (1/2)-(ratio 3 1 0+ratio 3 1 1)/2=1/4 := by norm_num [ratio]
end SelfNormalizedBinarySampleBiasTest
