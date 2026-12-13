/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CappedSelectiveSurvivalPeak
import Mathlib.Tactic

/-! # Simultaneous peak-normalized objectives under selective survival

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9 and flat sources, p. 173. Vadhan bounds the largest point probability of a source. This pre-survival capped allocation and its comparison after selective thinning are derived here. -/

namespace CappedSelectiveSurvivalPeakTest
open MathlibExt.InformationTheory.CappedSelectiveSurvivalPeak

example : peak (fun _ : Unit ↦ 1/3) (fun _ ↦ 1)=1/3 := by simp [peak]

end CappedSelectiveSurvivalPeakTest
