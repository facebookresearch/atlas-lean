/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitLengthTreeGridEmbeddingInstance) :
    unitLengthTreeGridEmbeddingDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitLengthTreeGridEmbeddingFeasible i := by
  simp [unitLengthTreeGridEmbeddingDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : UnitLengthTreeGridEmbeddingInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : UnitLengthTreeGridEmbeddingInstance := (3, [(0, 1), (1, 2)])

/-- The graph of `p3` is the path graph on three vertices. -/
private theorem p3_graph : Graph p3 = SimpleGraph.pathGraph 3 := by
  ext u v
  rw [graph_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The path is a tree laid out along the `x`-axis at `(0, 0)`, `(1, 0)`, `(2, 0)`: accepted. -/
example : unitLengthTreeGridEmbeddingDec (bitEncode p3) = true := by
  have hw : WellFormed p3 :=
    ⟨by decide, by rw [p3_graph]; exact SimpleGraph.isTree_pathGraph_add_one 2⟩
  have hf : UnitLengthTreeGridEmbeddingFeasible p3 := by
    let f : Fin 3 → StatMech.Lattice.Site 2 := ![![0, 0], ![1, 0], ![2, 0]]
    have hadj : ∀ a b : Fin 3, (a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ p3.2 ∨ ((b : ℕ), (a : ℕ)) ∈ p3.2)) →
        (f a 0 - f b 0).natAbs + (f a 1 - f b 1).natAbs = 1 := by
      decide
    have hinj : ∀ a b : Fin 3, f a 0 = f b 0 → a = b := by
      decide
    refine ⟨⟨⟨f, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
    · rw [graph_adj] at h
      rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
      exact hadj a b h
    · exact hinj a b (congrFun h 0)
  simp [unitLengthTreeGridEmbeddingDec, bitDecode_bitEncode, hw, hf]

/-- The star with centre `0` and five leaves `1, …, 5`. -/
private abbrev star5 : UnitLengthTreeGridEmbeddingInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4),
    (0, 5)])

/-- A unit step in the grid is one of four directions. -/
private theorem unit_step (x y : StatMech.Lattice.Site 2)
    (h : (StatMech.Lattice.hypercubicLattice 2).Adj x y) :
    (y 0 - x 0 = 1 ∧ y 1 - x 1 = 0) ∨ (y 0 - x 0 = -1 ∧ y 1 - x 1 = 0) ∨
      (y 0 - x 0 = 0 ∧ y 1 - x 1 = 1) ∨ (y 0 - x 0 = 0 ∧ y 1 - x 1 = -1) := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two] at h
  omega

/-- The index of a unit step among the four directions. -/
private def dir (a b : ℤ) : Fin 4 :=
  if a = 1 then 0 else if a = -1 then 1 else if b = 1 then 2 else 3

/-- Two unit steps with the same direction index are equal. -/
private theorem dir_inj {a b c e : ℤ}
    (h1 : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1))
    (h2 : (c = 1 ∧ e = 0) ∨ (c = -1 ∧ e = 0) ∨ (c = 0 ∧ e = 1) ∨ (c = 0 ∧ e = -1))
    (h : dir a b = dir c e) : a = c ∧ b = e := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert h <;> decide

/-- The star with five leaves is a tree, but a grid point has only four neighbours, so two
leaves would share a point: the well-formed instance is rejected. -/
example : WellFormed star5 ∧ unitLengthTreeGridEmbeddingDec (bitEncode star5) = false := by
  have hadj : ∀ i : Fin 6, i ≠ 0 → (Graph star5).Adj 0 i := fun i hi => by
    rw [graph_adj]
    fin_cases i <;> simp_all
  have htree : (Graph star5).IsTree := by
    have : Graph star5 = SimpleGraph.starGraph 0 := by
      ext u v
      rw [graph_adj, SimpleGraph.starGraph_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [this]
    exact SimpleGraph.isTree_starGraph 0
  have h : ¬ UnitLengthTreeGridEmbeddingFeasible star5 := by
    rintro ⟨f⟩
    let leaf : Fin 5 → Fin 6 := fun j => j.succ
    let d : Fin 5 → Fin 4 := fun j =>
      dir (f (leaf j) 0 - f 0 0) (f (leaf j) 1 - f 0 1)
    have hd : Function.Injective d := by
      intro j k hjk
      have sj := unit_step _ _ (f.toHom.map_adj (hadj (leaf j) (Fin.succ_ne_zero j)))
      have sk := unit_step _ _ (f.toHom.map_adj (hadj (leaf k) (Fin.succ_ne_zero k)))
      obtain ⟨e0, e1⟩ := dir_inj sj sk hjk
      have e0' : f (leaf j) 0 - f 0 0 = f (leaf k) 0 - f 0 0 := e0
      have e1' : f (leaf j) 1 - f 0 1 = f (leaf k) 1 - f 0 1 := e1
      have heq : f (leaf j) = f (leaf k) := by
        funext c
        fin_cases c
        · change f (leaf j) 0 = f (leaf k) 0
          omega
        · change f (leaf j) 1 = f (leaf k) 1
          omega
      exact Fin.succ_injective _ (f.injective heq)
    have := Fintype.card_le_of_injective d hd
    simp at this
  exact ⟨⟨by decide, htree⟩, by simp [unitLengthTreeGridEmbeddingDec, bitDecode_bitEncode, h]⟩

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : UnitLengthTreeGridEmbeddingInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

/-- The 4-cycle is the unit square `(0, 0), (1, 0), (1, 1), (0, 1)` of the grid. -/
private theorem c4_feasible : UnitLengthTreeGridEmbeddingFeasible c4 := by
  let f : Fin 4 → StatMech.Lattice.Site 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]
  have hadj : ∀ a b : Fin 4, (a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c4.2 ∨ ((b : ℕ), (a : ℕ)) ∈ c4.2)) →
      (f a 0 - f b 0).natAbs + (f a 1 - f b 1).natAbs = 1 := by
    decide
  have hinj : ∀ a b : Fin 4, f a 0 = f b 0 → f a 1 = f b 1 → a = b := by
    decide
  refine ⟨⟨⟨f, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
  · rw [graph_adj] at h
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    exact hadj a b h
  · exact hinj a b (congrFun h 0) (congrFun h 1)

/-- The graph must be a tree: the 4-cycle embeds as the unit square, but it is malformed. -/
example : UnitLengthTreeGridEmbeddingFeasible c4 ∧ ¬ WellFormed c4 := by
  refine ⟨c4_feasible, fun h => ?_⟩
  have a : ∀ u v : Fin 4, (u, v) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 3), (3, 2), (2, 1)] →
      (Graph c4).Adj u v := fun u v huv => by
    rw [graph_adj]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have e := (h.2.isAcyclic.subsingleton_path 0 1).elim
    ⟨SimpleGraph.Walk.cons (a 0 1 (by simp)) .nil, by simp⟩
    ⟨SimpleGraph.Walk.cons (a 0 3 (by simp)) (SimpleGraph.Walk.cons (a 3 2 (by simp))
      (SimpleGraph.Walk.cons (a 2 1 (by simp)) .nil)), by rw [SimpleGraph.Walk.isPath_def]; simp⟩
  have := congrArg (fun p : (Graph c4).Path 0 1 => p.1.length) e
  simp at this

/-- An edge listed in both directions is malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1), (1,
        0)]) : UnitLengthTreeGridEmbeddingInstance) := fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitLengthTreeGridEmbeddingDec [true] = false := by
  have h : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
  simp [unitLengthTreeGridEmbeddingDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
