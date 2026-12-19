/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EmptyProbeRunBalancing
import Mathlib.Tactic

/-! # Run-length tails for unsuccessful forward probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67. Vadhan avoids collisions in a static table. The deterministic layout optimization here is for forward probing up to the first empty slot; there is no randomness assumption on the layout. -/

open MathlibExt.Combinatorics.EmptyProbeRunBalancing
namespace EmptyProbeRunBalancingTest
-- Four occupied slots and two empties: equal runs leave no lookup longer than three
-- probes, whereas one four-slot cluster creates two such starting positions.
example : tail (fun _ : Bool ↦ 2) 2=0 ∧ tail (fun i : Bool ↦ if i then 4 else 0) 2=2 := by
  decide +kernel
end EmptyProbeRunBalancingTest
