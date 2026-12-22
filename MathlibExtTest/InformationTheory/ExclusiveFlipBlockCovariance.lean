/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExclusiveFlipBlockCovariance
import Mathlib.Tactic

/-! # Exclusive block perturbations of symbol readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing symbols. The exclusive block perturbation and its unknown-amplitude covariance inverse are derived here. -/

namespace ExclusiveFlipBlockCovarianceTest
open MathlibExt.InformationTheory.ExclusiveFlipBlockCovariance

example : cov id (fun _ : Bool ↦ (1/3:ℝ)) (fun _ ↦ 3) true false= -1 := by norm_num [cov]

end ExclusiveFlipBlockCovarianceTest
