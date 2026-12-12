/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SyndromeWalkLeaderDistance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Shortest walks for syndrome decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problems 5.4–5.5, pp. 160–162. Vadhan asks about linear-code weight and parity-check decoding. The shortest-walk budget equivalence and repeated-coordinate shortening argument are derived here. -/

open MathlibExt.InformationTheory.SyndromeWalkLeaderDistance
namespace SyndromeWalkLeaderDistanceTest
-- A three-step route flipping one index twice leaves just the other in its binary
-- support. Its syndrome is unchanged when the two repeated flips are dropped.
example : support [true,false,true]={false} ∧
    ([true,false,true].map (fun _ ↦ (1 : ZMod 2))).sum=1 := by decide +kernel
end SyndromeWalkLeaderDistanceTest
