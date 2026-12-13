/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedExposureWalkChord
import Mathlib.Tactic

/-! # Two independently calibrated lag mixtures on one walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan advances a walk by its transition matrix. The two pooled horizons and the unknown one-step operator are introduced here. -/

namespace PairedExposureWalkChordTest
open MathlibExt.Probability.PairedExposureWalkChord

example (r : ℝ) : endpoint (1 : Matrix Bool Bool ℝ) r = 1 := by simp [endpoint]

end PairedExposureWalkChordTest
