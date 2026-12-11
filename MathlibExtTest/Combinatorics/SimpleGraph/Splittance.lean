/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Splittance
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset

-- On a pentagon two edits are necessary and sufficient. The corrected Durfee number is
-- three, but two also minimizes the sequence: the minimizing prefix need not be unique.
example : (cycleGraph 5).splittance = 2 ∧
    splittanceSequence (fun i => (cycleGraph 5).degree i) 2 =
      splittanceSequence (fun i => (cycleGraph 5).degree i) 3 := by
  have deg (i : Fin 5) : (cycleGraph 5).degree i = 2 := cycleGraph_degree_three_le
  have sorted : Antitone fun i => (cycleGraph 5).degree i := fun _ _ _ => by simp [deg]
  have h := (hammerSimeone_splittance _ sorted).2
  refine ⟨h.trans (by decide +kernel), by decide +kernel⟩

-- An actual optimal edit on C₅: add the chord 0--2 and remove the edge 3--4. The first
-- three vertices are now a clique; the last two are independent.
private abbrev fixedPentagon : SimpleGraph (Fin 5) :=
  (cycleGraph 5 ⊔ edge 0 2) \ edge 3 4

example : fixedPentagon.splittance = 0 ∧
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect fixedPentagon := by
  have zero : fixedPentagon.splittance = 0 := by
    apply (splittance_eq_zero_iff _).mpr
    refine ⟨({0, 1, 2} : Set (Fin 5)), ?_, ?_⟩
    · simp only [isClique_iff, Set.Pairwise, Set.mem_insert_iff, Set.mem_singleton_iff,
        fixedPentagon, sdiff_adj, sup_adj, edge_adj]
      intro x _ y _ _; fin_cases x <;> fin_cases y <;> first | contradiction | decide
    · simp only [isIndepSet_iff, Set.Pairwise, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, fixedPentagon, sdiff_adj, sup_adj, edge_adj]
      intro x _ y _ _; fin_cases x <;> fin_cases y <;> first | contradiction | decide
  exact ⟨zero, isPerfect_of_splittance_eq_zero _ zero⟩

-- A four-cycle is one edit away, even though no independent/clique partition exists yet.
example : (cycleGraph 4).splittance = 1 ∧
    ¬∃ C : Set (Fin 4), (cycleGraph 4).IsClique C ∧ (cycleGraph 4).IsIndepSet Cᶜ := by
  have deg (i : Fin 4) : (cycleGraph 4).degree i = 2 := cycleGraph_degree_three_le
  have sorted : Antitone fun i => (cycleGraph 4).degree i := fun _ _ _ => by simp [deg]
  have h : (cycleGraph 4).splittance = 1 := (hammerSimeone_splittance _ sorted).2.trans
    (by decide +kernel)
  exact ⟨h, fun split => by have zero := (splittance_eq_zero_iff _).mpr split; omega⟩

-- A genuine nonconstant degree sequence: 3,1,1,1. The center followed by one leaf gives
-- the optimizing two-vertex clique. The recognition criterion recovers a split partition.
private abbrev claw := starGraph (0 : Fin 4)

example : claw.splittance = 0 ∧ ∃ C : Set (Fin 4), claw.IsClique C ∧ claw.IsIndepSet Cᶜ := by
  have d (i : Fin 4) : claw.degree i = ![3,1,1,1] i := by
    exact (by decide +kernel : ∀ j : Fin 4, claw.degree j = ![3,1,1,1] j) i
  have sorted : Antitone fun i => claw.degree i := by
    simp_rw [d]; exact (by decide : ∀ (i j : Fin 4), i ≤ j → ![3,1,1,1] j ≤ ![3,1,1,1] i)
  have split := (exists_splitPartition_iff_degree_sum claw sorted).mpr (by decide +kernel)
  exact ⟨(splittance_eq_zero_iff _).mpr split, split⟩
