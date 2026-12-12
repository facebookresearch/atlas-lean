/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntervalSecretListWindows
import Mathlib.Tactic

/-! # Safe lists for interval disagreement profiles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, two-secret question model, p. 163. Vadhan asks for lists meeting the hidden pair. The interval restriction, lie allowance and weighted list rule are derived here. -/

namespace IntervalSecretListWindowsTest
open MathlibExt.InformationTheory.IntervalSecretListWindows
example : safe (fun _ : Bool ↦ (2:ℤ)) (fun _ ↦ 6) 3 ∅ := by
  intro i _ j _ _; norm_num
end IntervalSecretListWindowsTest
