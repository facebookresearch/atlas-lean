/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.JointFirstWitnessOwners
import Mathlib.Tactic

/-! # Joint owners under a shared random witness order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, Theorem 2.34 and its first-clause assignment, pp. 29–30. Vadhan singles out the first satisfied clause in counting a DNF. Randomizing the common order and computing both labeled owners is proved here. -/

open MathlibExt.Combinatorics.JointFirstWitnessOwners
namespace JointFirstWitnessOwnersTest
-- With one shared priority, two different clauses cannot both own the same witness set.
example (s : Equiv.Perm (Fin 2)) : ¬(wins s {0,1} 0 ∧ wins s {0,1} 1) := by
  rintro ⟨a,b⟩; have e := s.injective (le_antisymm (a.2 1 (by simp)) (b.2 0 (by simp))); omega
end JointFirstWitnessOwnersTest
