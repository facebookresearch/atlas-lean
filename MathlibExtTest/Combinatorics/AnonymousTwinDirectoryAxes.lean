/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnonymousTwinDirectoryAxes
import Mathlib.Tactic

/-! # Hidden directory axes from uncolored collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static address hashing, p. 67. Vadhan uses equality of hash addresses to describe collisions. The two-directory grid representation and its rigidity are derived here. -/

namespace AnonymousTwinDirectoryAxesTest
open MathlibExt.Combinatorics.AnonymousTwinDirectoryAxes

example : ¬collides (fun i _ : Bool ↦ i) (fun _ j : Bool ↦ j) true false false true := by
  simp [collides]

end AnonymousTwinDirectoryAxesTest
