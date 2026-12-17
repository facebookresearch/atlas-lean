/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PartialPivotCutMaskRigidity
import Mathlib.Tactic

/-! # Imperfect column suppression in squared cut contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts, pp. 31–32. Vadhan evaluates the expected score of a random cut. These row-pair interaction contrasts and their blind calibration are derived here. -/

namespace PartialPivotCutMaskRigidityTest
open MathlibExt.Combinatorics.PartialPivotCutMaskRigidity

example : scans (fun i j : Bool ↦ if i && j then -1 else 1)
    (fun _ ↦ 1/2) false true true=(0,1/2) := by norm_num [scans,Fintype.sum_bool]

end PartialPivotCutMaskRigidityTest
