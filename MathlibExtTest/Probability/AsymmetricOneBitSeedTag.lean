/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AsymmetricOneBitSeedTag
import Mathlib.Tactic

/-! # Statistical distance with one noisy bit about the seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, statistical difference, p. 169; §6.2.1, strong extractors, pp. 178–179. Vadhan compares joint seed-output laws. The one-bit asymmetric reporting constraint and the sharp optimized separation are proved here. -/

namespace AsymmetricOneBitSeedTagTest
open MathlibExt.Probability.AsymmetricOneBitSeedTag
example : separation (fun i : Bool ↦ if i then 1/3 else -(1/4))
    (fun _ ↦ 1/4) (fun _ ↦ 3/4) id = 7/24 := by norm_num [separation,Fintype.sum_bool]
end AsymmetricOneBitSeedTagTest
