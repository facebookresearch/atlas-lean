/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenHubExcursionCalibration
import Mathlib.Tactic

/-! # Inverting short excursions through a hidden hub

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk matrices and hitting times, pp. 35–36. Vadhan describes finite transition rows and hitting times. The inverse from length-resolved observations at a single hidden hub is proved here. -/

open MathlibExt.Probability.HiddenHubExcursionCalibration
namespace HiddenHubExcursionCalibrationTest
-- One hidden hold halves a route with entrance and exit probabilities one quarter and one half.
example : excursion (fun _ : Unit ↦ 1/4) (fun _ ↦ 1/2) (1/2) 1 () ()=1/16 := by norm_num [excursion]
end HiddenHubExcursionCalibrationTest
