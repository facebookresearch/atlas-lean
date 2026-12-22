/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EverSeenVisitEfficiencyInverse
import Mathlib.Tactic

/-! # Ever-detected sites at two detector intensities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks and hitting, pp. 35–37. Vadhan considers hitting in finite walks. The imperfect detector, its two-intensity calibration and the killed-kernel inverse are proved here. -/

open MathlibExt.Probability.EverSeenVisitEfficiencyInverse
namespace EverSeenVisitEfficiencyInverseTest
example : seen 1 (1/2) (1/2)=2/3 := by norm_num [seen]
end EverSeenVisitEfficiencyInverseTest
