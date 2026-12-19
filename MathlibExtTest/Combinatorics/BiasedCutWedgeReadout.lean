/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BiasedCutWedgeReadout
import Mathlib.Tactic

/-! # Recovering edge and wedge weights from biased cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts, pp. 31–32; §3.5.4, variance, pp. 68–69. Vadhan analyzes random cuts and finite second moments. The biased cut covariance classes and inverse measurements are proved here. -/

open MathlibExt.Combinatorics.BiasedCutWedgeReadout
namespace BiasedCutWedgeReadoutTest
example : cov (1/4) 1=3/64 := by norm_num [cov]
end BiasedCutWedgeReadoutTest
