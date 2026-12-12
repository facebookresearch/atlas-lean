/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BiasedBirthdayRepeatLabels
import Mathlib.Tactic

/-! # Label of a first birthday collision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random functions and collisions, Definition 3.21, pp. 64, 66–67. Vadhan studies collisions of random function outputs. This result assumes fresh independent labels with arbitrary masses and resolves a first repeat by its unordered prefix support, not a path of a frozen map. -/

open MathlibExt.Probability.BiasedBirthdayRepeatLabels
namespace BiasedBirthdayRepeatLabelsTest
-- With masses 1/3 and 2/3, two consecutive true draws on a singleton prefix have mass 4/9.
private noncomputable def p (b : Bool) : ℝ := if b then 2/3 else 1/3
example : fiber p {true} true=4/9 := by
  have h := (law p (fun b ↦ by cases b <;> norm_num [p]) {true}).1 true
  rw [h]; norm_num [p]
end BiasedBirthdayRepeatLabelsTest
