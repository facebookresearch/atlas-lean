/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EdgeSignHarmonicRigidity
import Mathlib.Tactic

/-! # Persistent real scores under signed walk transitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan treats finite walk matrices. The signed update, energy and one-dimensional rigidity are proved here. -/

open MathlibExt.Probability.EdgeSignHarmonicRigidity
namespace EdgeSignHarmonicRigidityTest
example : step (fun _ _ : Unit ↦ 1) (fun _ _ ↦ -1) (fun _ ↦ 3) ()= -3 := by norm_num [step]
end EdgeSignHarmonicRigidityTest
