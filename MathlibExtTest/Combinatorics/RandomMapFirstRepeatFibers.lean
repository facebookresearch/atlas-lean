/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomMapFirstRepeatFibers
import Mathlib.Tactic

/-! # Return positions of a first hash-orbit repeat

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static table example, pp. 66–67. Vadhan analyzes collisions between fixed keys. This enumeration concerns an adaptive orbit of a uniform full table, not a merely pairwise independent family. -/

open MathlibExt.Combinatorics.RandomMapFirstRepeatFibers Finset
namespace RandomMapFirstRepeatFibersTest
-- A three-point table with a prescribed two-point orbit prefix has one free table
-- entry. Exactly three maps realize the first repeat at either one of the two positions.
open Classical in
example (v : Fin 2 ↪ Fin 3) (j : Fin 2) : (univ.filter (follows v j)).card=3 := by
  classical
  simpa using (fiber v j).1
end RandomMapFirstRepeatFibersTest
