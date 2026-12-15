/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoForestsDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoForestsInstance) :
    partitionIntoForestsDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoForestsFeasible i := by
  simp [partitionIntoForestsDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoForestsInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle's edge list spans the complete graph. -/
private theorem tri_top : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The complete graph on three vertices has a cycle: `0 - 1` and `0 - 2 - 1` are two paths. -/
private theorem top_not_acyclic : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := fun h => by
  have e := (h.subsingleton_path 0 1).elim
    ⟨SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) .nil, by simp⟩
    ⟨SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 1) .nil),
      by rw [SimpleGraph.Walk.isPath_def]; decide⟩
  have := congrArg
    (fun p : (⊤ : SimpleGraph (Fin 3)).Path 0 1 => p.1.length) e
  simp at this

/-- A class of at most two vertices induces a forest. -/
private theorem acyclic_of_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) [Fintype S]
    (h : Fintype.card S ≤ 2) : (G.induce S).IsAcyclic :=
  SimpleGraph.IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h)

/-- The edge `{0, 1}` and the vertex `{2}` are two forests covering the triangle. -/
private theorem tri_feasible_two : PartitionIntoForestsFeasible (tri 2) := by
  refine ⟨2, le_rfl, fun v => if (v : ℕ) = 2 then 1 else 0, fun j => acyclic_of_card _ _ ?_⟩
  rw [Fintype.card_subtype]
  fin_cases j <;> decide

/-- The triangle splits into two forests: the decision problem accepts the bound `2`. -/
example : partitionIntoForestsDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) := by unfold WellFormed; decide
  simp [partitionIntoForestsDec, bitDecode_bitEncode, hw, tri_feasible_two]

/-- One class would hold the whole triangle, which has a cycle: the well-formed bound `1` is
rejected. -/
example : WellFormed (tri 1) ∧ partitionIntoForestsDec (bitEncode (tri 1)) = false := by
  have h : ¬ PartitionIntoForestsFeasible (tri 1) := by
    rintro ⟨k, hk, c, hc⟩
    have hS : {v | c v = c 0} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Fin.ext (by have := (c v).isLt; have := (c 0).isLt; change k ≤ 1 at hk; omega)
    have hac := hc (c 0)
    rw [hS] at hac
    have hG : Graph (tri 1) = ⊤ := tri_top
    exact top_not_acyclic (hG ▸ hac.embedding (SimpleGraph.induceUnivIso _).symm.toEmbedding)
  exact ⟨by unfold WellFormed; decide, by simp [partitionIntoForestsDec, bitDecode_bitEncode, h]⟩

/-- A forest need not be a clique: the path `0 - 1 - 2` is one forest, so the bound `1` is
accepted. -/
example : partitionIntoForestsDec
    (bitEncode ((3, [(0, 1), (1, 2)], 1) : PartitionIntoForestsInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : PartitionIntoForestsInstance) := by
    unfold WellFormed; decide
  have hp : Graph ((3, [(0, 1), (1, 2)], 1) : PartitionIntoForestsInstance) =
      SimpleGraph.pathGraph 3 := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hf : PartitionIntoForestsFeasible ((3, [(0, 1), (1, 2)],
      1) : PartitionIntoForestsInstance) :=
    ⟨1, le_rfl, fun _ => 0, fun _ => by
      rw [hp]; exact (SimpleGraph.isTree_pathGraph_add_one 2).isAcyclic.induce _⟩
  simp [partitionIntoForestsDec, bitDecode_bitEncode, hw, hf]

/-- The bound may not exceed the number of vertices, although four classes are feasible. -/
example : PartitionIntoForestsFeasible (tri 4) ∧ ¬ WellFormed (tri 4) := by
  refine ⟨⟨3, by decide, fun v => v, fun j => acyclic_of_card _ _ ?_⟩, by unfold WellFormed; decide⟩
  rw [Fintype.card_subtype]
  fin_cases j <;> decide

/-- The bound must be positive. -/
example : ¬ WellFormed (tri 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoForestsDec [true] = false := by
  have h : bitDecode (α := PartitionIntoForestsInstance) [true] = none := rfl
  simp [partitionIntoForestsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests
