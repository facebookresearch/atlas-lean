/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatPairSquareFloorRigidity
import Mathlib.Tactic

/-! # Flat-pair contrast recovery behind an unknown floor

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan considers uniform laws on finite supports. The centered squared pair readouts with a common floor and their dimension threshold are derived here. -/

namespace FlatPairSquareFloorRigidityTest
open MathlibExt.InformationTheory.FlatPairSquareFloorRigidity

example : panel (fun i : Bool ↦ if i then 3 else -3) 7 true false=7 := by norm_num [panel]

end FlatPairSquareFloorRigidityTest
