/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.DCJDistance

/-!
# Tests for the DCJ distance formula

A genome is at distance `0` from itself, so the formula gives `2C + I = 2N` for `A = B`. On two
genes, the linear chromosome with the single adjacency `{1, 2}` is one DCJ (cutting that
adjacency) away from the genome of four telomeres and no fewer, so the formula gives
`2C + I = 2` for this pair.
-/

namespace WantedExt.Biology.ComputationalBiology.DCJDistanceWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian

/-- At most `0` DCJs transform `A` into `B` only when `A = B`. -/
private theorem eq_of_dcjWithin_zero {V : Type} {A B : SimpleGraph V} (h : DCJWithin A B 0) :
    A = B := by
  obtain ⟨l, hlen, hhead, hlast, -⟩ := h
  match l, hlen, hhead, hlast with
  | [a], _, hhead, hlast =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
    exact hhead ▸ hlast

/-- A genome is at DCJ distance `0` from itself, so `2C + I = 2N` for `A = B`. -/
example {N : ℕ} (B : SimpleGraph (Fin (2 * N))) (hB : IsGenome B) :
    2 * numCycles B B + numOddPaths B B = 2 * N := by
  obtain ⟨d, hd, -, hmin⟩ := dcj_distance B B hB hB
  have h0 : d = 0 := Nat.le_zero.1 (hmin 0 ⟨[B], by simp, rfl, rfl, List.isChain_singleton B⟩)
  subst h0
  omega

/-- The linear chromosome with the single adjacency `{1, 2}` on two genes. -/
private def oneAdj : SimpleGraph (Fin (2 * 2)) := SimpleGraph.edge 1 2

private theorem oneAdj_adj {x y : Fin (2 * 2)} :
    oneAdj.Adj x y ↔ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) := by
  unfold oneAdj
  rw [SimpleGraph.edge_adj]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem oneAdj_genome : IsGenome oneAdj := by
  intro v x y hx hy
  rw [oneAdj_adj] at hx hy
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | exact absurd h (by decide)

private theorem bot_genome : IsGenome (⊥ : SimpleGraph (Fin (2 * 2))) :=
  fun _ _ _ h => h.elim

/-- Cutting the adjacency `{1, 2}` leaves four telomeres. -/
private theorem oneAdj_dcj : IsDCJ oneAdj ⊥ := by
  refine Or.inl ⟨1, 2, oneAdj_adj.2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
  ext x y
  simp only [SimpleGraph.bot_adj, false_iff, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    oneAdj_adj, not_and, not_not]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact Sym2.eq_swap

/-- For the chromosome with one adjacency and the genome of four telomeres, the distance is `1`,
so `2C + I = 2`. -/
example : 2 * numCycles oneAdj ⊥ + numOddPaths oneAdj ⊥ = 2 := by
  obtain ⟨d, hd, hwithin, hmin⟩ := dcj_distance oneAdj ⊥ oneAdj_genome bot_genome
  have h1 : d ≤ 1 := hmin 1 ⟨[oneAdj, ⊥], by simp, rfl, rfl,
    List.isChain_cons_cons.2 ⟨oneAdj_dcj, List.isChain_singleton _⟩⟩
  have h0 : d ≠ 0 := by
    rintro rfl
    have h := eq_of_dcjWithin_zero hwithin
    have h12 : oneAdj.Adj 1 2 := oneAdj_adj.2 (Or.inl ⟨rfl, rfl⟩)
    rw [h] at h12
    exact h12
  omega

end WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
