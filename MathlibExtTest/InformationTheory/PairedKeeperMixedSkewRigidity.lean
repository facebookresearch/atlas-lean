/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity
import Mathlib.Tactic

/-! # Noisy readouts of one survivor per ticket pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan models a flat source by uniform tickets on a set. The random paired support and mixed-cumulant detector inverse are derived here. -/

namespace PairedKeeperMixedSkewRigidityTest
open MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity

example : registers Bool.not (fun _ ↦ 1/2) (fun b ↦ if b then 4 else 1) false true=
    registers Bool.not (fun _ ↦ 1/2) (fun _ ↦ 2) false true := by norm_num [registers]

end PairedKeeperMixedSkewRigidityTest
