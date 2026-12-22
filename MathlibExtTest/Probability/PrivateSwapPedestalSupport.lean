/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateSwapPedestalSupport
import Mathlib.Tactic

/-! # Invisible private offsets on swap contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, second frequency moment, p. 76. Vadhan sketches frequency energy. We compare polarized energies after named label transpositions when each participating label adds an unknown charge. -/

namespace PrivateSwapPedestalSupportTest
open MathlibExt.Probability.PrivateSwapPedestalSupport

example : meter (fun b : Bool ↦ if b then 1 else 2) (fun b ↦ if b then 3 else 1)
    (fun _ ↦ 4) true false = 6 := by norm_num [meter]

end PrivateSwapPedestalSupportTest
