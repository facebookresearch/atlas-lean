/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RingAddressChoiceCalibration
import Mathlib.Tactic

/-! # Adjacent conflicts on a two-choice cyclic directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, hash maps and address collisions, pp. 64–67. Vadhan discusses key addresses and collisions. The cyclic two-choice experiment and its two-solution bound are proved here. -/

open MathlibExt.Combinatorics.RingAddressChoiceCalibration
namespace RingAddressChoiceCalibrationTest
example : edge Bool.not (fun b ↦ if b then 1/2 else 1/4) false=3/8 := by norm_num [edge]
end RingAddressChoiceCalibrationTest
