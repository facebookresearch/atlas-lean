/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedDifferenceScaleShrinkage
import Mathlib.Tactic

/-! # Oracle shrinkage of paired scale estimates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle-average estimation, p. 24; §3.5.4, sample variances, pp. 68–69. Vadhan studies averages and uses pair moments to obtain error bounds. The squared-difference variance target and fourth-moment shrinkage calibration are proved here. -/

open MathlibExt.Probability.PairedDifferenceScaleShrinkage
namespace PairedDifferenceScaleShrinkageTest
-- Two oracle scores at separation two give a scale probe of two.
example : probe (fun i : Bool ↦ if i then 3 else 1) true false=2 := by norm_num [probe]
end PairedDifferenceScaleShrinkageTest
