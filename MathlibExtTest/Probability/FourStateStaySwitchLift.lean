/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourStateStaySwitchLift
import Mathlib.Tactic

/-! # A reversible lift of a second-order binary observation rule

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2–2.4.3, pp. 36–40. Vadhan analyzes finite walks. The positive hidden lift for prescribed conditional switching probabilities is constructed here. -/

namespace FourStateStaySwitchLiftTest
open MathlibExt.Probability.FourStateStaySwitchLift

example : ∃ m : Bool × Bool → ℝ, (∑ i,m i)=1 := by
  obtain ⟨m,_,_,_,h,_⟩ := realize (fun _ ↦ 1/4) (fun _ ↦ 3/4) (fun _ ↦ by norm_num)
  exact ⟨m,h⟩

end FourStateStaySwitchLiftTest
