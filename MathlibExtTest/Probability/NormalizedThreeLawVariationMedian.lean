/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NormalizedThreeLawVariationMedian
import Mathlib.Tactic

/-! # Variation medians on the probability simplex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference, p. 169. Vadhan gives the half-norm formula for statistical distance. The three-source optimization and normalization penalty are proved here. -/

open MathlibExt.Probability.NormalizedThreeLawVariationMedian
namespace NormalizedThreeLawVariationMedianTest
example : cost (fun _ : Unit ↦ 0) (fun _ ↦ 1/4) (fun _ ↦ 1) (fun _ ↦ 1/2)=5/4 := by
  norm_num [cost]
end NormalizedThreeLawVariationMedianTest
