/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleBiasJointSamplingDesign
import Mathlib.Tactic

/-! # Joint sampling and averaging under one biased channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines an averaging sampler. Jointly purchasing precision and choosing weights against a single bounded bias is a separate design problem. -/

namespace SingleBiasJointSamplingDesignTest
open MathlibExt.Probability.SingleBiasJointSamplingDesign

example : bill (fun _ : Bool ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1/2) (fun _ ↦ 1/2) true
    = (17/16:ℝ) := by norm_num [bill,Fintype.sum_bool]

end SingleBiasJointSamplingDesignTest
