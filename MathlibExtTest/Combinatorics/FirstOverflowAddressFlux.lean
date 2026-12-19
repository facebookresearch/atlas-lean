/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FirstOverflowAddressFlux
import Mathlib.Tactic

/-! # First overflow at a named address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static hashing, pp. 66–67. Vadhan defines pairwise independent hashing and discusses static collisions. Full independence is assumed for the successive keys here; the named overflow law is proved here. -/

open MathlibExt.Combinatorics.FirstOverflowAddressFlux
namespace FirstOverflowAddressFluxTest
-- At a singleton address with capacity one, the first key fits and the second does not.
example : safe (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ 1) 1=1 ∧
    safe (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ 1) 2=0 := by
  norm_num [safe]
end FirstOverflowAddressFluxTest
