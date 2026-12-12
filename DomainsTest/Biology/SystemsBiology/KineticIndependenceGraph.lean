/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.KineticIndependenceGraph

open MathlibExt.Biology.Dynamics.ComplexBalanced KineticIndependence

namespace KineticIndependenceTest

-- A, D, B are 0, 1, 2. Reactions 0, 1, 2 are A → D, D → A, D → B.
private def fork : ReactionNetwork (Fin 3) (Fin 3) where
  src m i := if i = (if m = 0 then 0 else 1) then 1 else 0
  prod m i := if i = (if m = 0 then 1 else if m = 1 then 0 else 2) then 1 else 0

-- The separator cannot distinguish the two outgoing jumps by their displacements.
example : change fork 1 1 = -1 ∧ change fork 2 1 = -1 ∧
    change fork 1 0 ≠ change fork 2 0 ∧ change fork 1 2 ≠ change fork 2 2 := by decide

-- There is no A → B edge, although A and B are connected through D.
example : Parent fork 0 1 ∧ Parent fork 1 2 ∧ ¬ Parent fork 0 2 := by
  unfold Parent reactants change fork
  simp only [Set.mem_ofPred_eq]
  decide

-- An unchanged catalyst must not be lost by computing parents from negative changes only.
private def catalysis : ReactionNetwork Bool Unit where
  src _ i := if i then 0 else 1
  prod _ _ := 1

example : change catalysis () false = 0 ∧ Parent catalysis false true :=
  ⟨rfl, by decide, (), Nat.zero_lt_one, by decide⟩

-- A, D, B are 0, 1, 2. The channels are D → A + B, D → A, and D → B.
private def splitNetwork : ReactionNetwork (Fin 3) (Fin 3) where
  src _ i := if i = 1 then 1 else 0
  prod m i := if (i = 0 ∧ m ≠ 2) ∨ (i = 2 ∧ m ≠ 1) then 1 else 0

private def counts (m : Fin 3) : ℕ := if m = 0 then 2 else if m = 1 then 3 else 5

private def down : {v : ↥({1} : Set (Fin 3)) → ℤ // v ≠ 0} :=
  ⟨fun _ ↦ -1, fun h ↦ (show (-1 : ℤ) ≠ 0 by decide) (congrFun h ⟨1, by simp⟩)⟩

-- Looking only at the displacement on D includes all ten firings.
example : (∀ m, change splitNetwork m 1 = -1) ∧ (∑ m, counts m) = 10 := by decide

-- Tagging that same displacement by changes on *both* sides retains just the two shared firings.
example : taggedCount splitNetwork counts {0} {2} {1} down True True = 2 := by
  classical
  have hs (m i : Fin 3) : Changes splitNetwork {i} m ↔ change splitNetwork m i ≠ 0 := by simp [Changes]
  have hshared : ∀ m : Fin 3, change splitNetwork m 0 ≠ 0 → change splitNetwork m 2 ≠ 0 → m = 0 := by decide
  unfold taggedCount
  change _ = counts 0
  apply Finset.sum_eq_single (0 : Fin 3)
  · intro m hm hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact (hne (hshared m ((hs m 0).mp (hm.2.1.mpr trivial))
      ((hs m 2).mp (hm.2.2.mpr trivial)))).elim
  · intro h
    apply (h ?_).elim
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, iff_true_intro ((hs 0 0).mpr (by decide)),
      iff_true_intro ((hs 0 2).mpr (by decide))⟩
    funext j
    have hj : (j : Fin 3) = 1 := j.property
    change change splitNetwork 0 j = -1
    simpa only [hj] using (show change splitNetwork 0 1 = -1 by decide)

end KineticIndependenceTest
