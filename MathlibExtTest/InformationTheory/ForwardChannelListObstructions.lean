/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ForwardChannelListObstructions
import Mathlib.Tactic

/-! # Many-parent common reports for oriented substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, relative Hamming distance and decoding, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The directed channel, integer budgets and minimal incompatible families are proved here. -/

namespace ForwardChannelListObstructionsTest
open MathlibExt.InformationTheory.ForwardChannelListObstructions
example : edits (fun i : Bool ↦ if i then (0:Fin 3) else 1) (fun _ ↦ 1)=1 := by decide
end ForwardChannelListObstructionsTest
