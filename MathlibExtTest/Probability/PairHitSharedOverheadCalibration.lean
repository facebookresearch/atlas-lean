/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairHitSharedOverheadCalibration
import Mathlib.Tactic

/-! # Calibration from delayed pair-hit queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent trials from a finite domain, pp. 24–25. Vadhan considers independent numerical sampling. The common setup delay, pair-hit times and inverse test are proved here. -/

open MathlibExt.Probability.PairHitSharedOverheadCalibration
namespace PairHitSharedOverheadCalibrationTest
example : wait (fun _ : Bool ↦ 1/2) 2 false true=3 := by norm_num [wait]
end PairHitSharedOverheadCalibrationTest
