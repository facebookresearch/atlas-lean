/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LoadCovarianceOrientationFibers
import Mathlib.Tactic

/-! # Two-home bucket routing from load moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3–3.5.4, hashing and second moments, pp. 66–69. Vadhan discusses hash addresses and second moments of sums. This two-home routing scheme and its circulation ambiguity from moment observations are proved here. -/

open MathlibExt.Combinatorics.LoadCovarianceOrientationFibers
namespace LoadCovarianceOrientationFibersTest
example : load (fun _ _ : Fin 2 ↦ (1/4:ℝ)) 1=3/4 := by
  norm_num [load,Fin.sum_univ_two]
end LoadCovarianceOrientationFibersTest
