/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrescribedHashCollisionPartition
import Mathlib.Tactic

/-! # Exact collision partitions of tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan bounds pair collisions for a dictionary. The full equivalence-pattern fibers and their injection enumeration are derived here for unrestricted tables. -/

open MathlibExt.Probability.PrescribedHashCollisionPartition Finset
namespace PrescribedHashCollisionPartitionTest
-- Requiring keys zero and one to collide but not key two gives six tables into three
-- buckets: three names for the pair, then two names for the singleton.
example : #{h : Fin 3 → Fin 3 | h 0=h 1 ∧ h 1 ≠ h 2} = 6 := by decide +kernel
private def label (i : Fin 3) : Bool := decide (i=2)
private def table (i : Fin 3) : Fin 3 := if i=2 then 1 else 0
private lemma table_realizes : Realizes label table := by
  unfold Realizes; decide +kernel
private lemma label_onto : Function.Surjective label := by
  intro c; cases c
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

-- The same six tables, now counted by `count`: the pattern has two classes, so the count is
-- the falling factorial $(3)_2 = 6$.
open Classical in
example : #{h : Fin 3 → Fin 3 | Realizes label h} = 6 := by
  have h := (count (B := Fin 3) label label_onto).1
  simp only [Fintype.card_fin, Fintype.card_bool] at h
  convert h using 3
  · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  · rfl

-- For the table above, exactly one bucket is unused and exactly one bucket joins each class.
open Classical in
example : #{b : Fin 3 | ∀ i, table i ≠ b} = 1 ∧
    ∀ c : Bool, #{b : Fin 3 | ∀ i, table i = b ↔ label i = c} = 1 := by
  obtain ⟨unused, joins⟩ := (count (B := Fin 3) label label_onto).2 table table_realizes
  simp only [Fintype.card_fin, Fintype.card_bool] at unused
  refine ⟨?_, fun c ↦ ?_⟩
  · convert unused using 3
  · convert joins c using 3
end PrescribedHashCollisionPartitionTest
