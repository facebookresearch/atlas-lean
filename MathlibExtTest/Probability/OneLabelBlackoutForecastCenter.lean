/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneLabelBlackoutForecastCenter
import Mathlib.Tactic

/-! # A forecast center for unknown single-label blackouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan studies averages under a reference sampling law. This forecast must be chosen before discovering which label is excluded and all other probabilities renormalized. -/

namespace OneLabelBlackoutForecastCenterTest
open MathlibExt.Probability.OneLabelBlackoutForecastCenter

example : loss (fun _ : Bool ↦ 1/2) (fun _ ↦ 1/2) false=1 := by
  norm_num [loss,Fintype.sum_bool]

end OneLabelBlackoutForecastCenterTest
