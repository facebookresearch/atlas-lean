/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ImbalancedDonorPanelCalibration
import Mathlib.Tactic

/-! # Unbalanced donor quotas under heterogeneous sign readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, binary corruption models, pp. 132–134; §3.5.4, moments of samples, pp. 68–69. Vadhan treats coordinate corruption and sample moments. The without-replacement donor model and its moment calibration are derived here. -/

namespace ImbalancedDonorPanelCalibrationTest
open MathlibExt.InformationTheory.ImbalancedDonorPanelCalibration
example : centered 5 (1/5) 1 1 1=(-(6/25),-(8/125)) := by norm_num [centered]
end ImbalancedDonorPanelCalibrationTest
