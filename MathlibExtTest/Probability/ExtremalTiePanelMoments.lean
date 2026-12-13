/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExtremalTiePanelMoments
import Mathlib.Tactic

/-! # Sharp tie mass with two count moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, voting and repetition, pp. 22–23. Vadhan discusses independent repetitions and majority decisions. The fixed-moment extremum for possibly dependent votes is derived here. -/

namespace ExtremalTiePanelMomentsTest
open MathlibExt.Probability.ExtremalTiePanelMoments

example : law 1 (1/2) (1/2) (fun x ↦ if x= -1 then 0 else 1/2) := by
  norm_num [law,show Finset.Icc (-1:ℤ) 1={-1,0,1} by ext i; simp; omega]

end ExtremalTiePanelMomentsTest
