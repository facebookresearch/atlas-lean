/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrescribedHashCollisionPartition
import Mathlib.Tactic

/-! # Exact collision partitions of random tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan bounds pair collisions for a dictionary. The full equivalence-pattern fibers and their injection enumeration are derived here for unrestricted tables. -/

open MathlibExt.Probability.PrescribedHashCollisionPartition Finset
namespace PrescribedHashCollisionPartitionTest
-- Requiring keys zero and one to collide but not key two gives six tables into three
-- buckets: three names for the pair, then two names for the singleton.
example : #{h : Fin 3 → Fin 3 | h 0=h 1 ∧ h 1 ≠ h 2} = 6 := by decide +kernel
private def label (i : Fin 3) : Bool := decide (i=2)
example : Realizes label (fun i ↦ if i=2 then (1 : Fin 3) else 0) := by
  unfold Realizes; decide +kernel
end PrescribedHashCollisionPartitionTest
