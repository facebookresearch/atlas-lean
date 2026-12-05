/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolarDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph WellFormed
  PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesMonopolarDec (bitEncode i) = true ↔
      MonopolarWellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesMonopolarDec, bitDecode_bitEncode]

/-- A graph in which any two distinct vertices are adjacent is monopolar: take the empty stable
set. -/
private theorem isMonopolar_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsMonopolar G :=
  ⟨∅, by simp, fun u v huv _ => h u.1 v.1 fun e => huv (Subtype.ext e)⟩

/-- A graph is not monopolar when the complement of every independent set, given by its
indicator `s`, contains an induced path `u - v - w`. -/
private theorem not_isMonopolar {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ s : Fin n → Bool, (∀ u v, s u = true → s v = true → ¬ G.Adj u v) →
      ∃ u v w, s u = false ∧ s v = false ∧ s w = false ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
        ¬ G.Adj u w) :
    ¬ IsMonopolar G := by
  classical
  rintro ⟨A, hA, hc⟩
  obtain ⟨u, v, w, hu, hv, hw, huw, huv, hvw, hnuw⟩ := h (fun x => decide (x ∈ A))
    (fun u v hu hv hadj => hA (by simpa using hu) (by simpa using hv) hadj.ne hadj)
  simp only [decide_eq_false_iff_not] at hu hv hw
  have hr : (G.induce Aᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
    (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv).reachable.trans
      (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw).reachable
  exact hnuw (hc ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Subtype.val e)) hr)

/-- The single edge `0 - 1`, to be covered by `K` cliques. -/
private abbrev edge (K : ℕ) : PartitionIntoCliquesInstance := (2, [(0, 1)], K)

/-- Two vertices and no edge, to be covered by one clique. -/
private abbrev twoIsolated : PartitionIntoCliquesInstance := (2, [], 1)

/-- The wheel `W₄` (the square `1 - 3 - 2 - 4 - 1` and a hub `0`), to be covered by two
cliques. -/
private abbrev wheel : PartitionIntoCliquesInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)], 2)

/-- The edge with one clique is a monopolar PARTITION INTO CLIQUES instance, covered by the
single clique `{0, 1}`; the decision problem accepts it. -/
example : partitionIntoCliquesMonopolarDec (bitEncode (edge 1)) = true := by
  have hadj : ∀ u v : Fin 2, u ≠ v → (Graph (edge 1)).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hw : MonopolarWellFormed (edge 1) :=
    ⟨by unfold WellFormed; decide, isMonopolar_of_adj _ hadj⟩
  have hf : PartitionIntoCliquesFeasible (edge 1) :=
    ⟨1, le_rfl, fun _ => 0, fun _ u _ v _ huv => hadj u v huv⟩
  simp [partitionIntoCliquesMonopolarDec, bitDecode_bitEncode, hw, hf]

/-- Two non-adjacent vertices do not form a clique, so one clique cannot cover them. -/
private theorem twoIsolated_infeasible : ¬ PartitionIntoCliquesFeasible twoIsolated := by
  rintro ⟨k, hk, c, hc⟩
  have hk1 : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hk1 with rfl | rfl
  · exact (c 0).elim0
  · have h := hc 0 (show c 0 = 0 from Subsingleton.elim _ _)
      (show c 1 = 0 from Subsingleton.elim _ _) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Two isolated vertices form a stable set, so the graph is monopolar and the instance is well
formed; the decision problem rejects it. -/
example : MonopolarWellFormed twoIsolated ∧
    partitionIntoCliquesMonopolarDec (bitEncode twoIsolated) = false := by
  have hw : MonopolarWellFormed twoIsolated :=
    ⟨by unfold WellFormed; decide,
      ⟨Set.univ, fun u _ v _ _ h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h,
        fun u => absurd u.2 (by simp)⟩⟩
  exact ⟨hw, by simp [partitionIntoCliquesMonopolarDec, bitDecode_bitEncode,
    twoIsolated_infeasible]⟩

set_option synthInstance.maxSize 4096 in
/-- Malformed: the wheel is a well-formed PARTITION INTO CLIQUES instance that the parent
problem accepts (cliques `{0, 1, 3}` and `{2, 4}`), but it is not monopolar (checked over all
`32` vertex subsets), so this problem rejects it. -/
example : WellFormed wheel ∧ PartitionIntoCliquesFeasible wheel ∧
    PartitionIntoCliques.partitionIntoCliquesDec (bitEncode wheel) = true ∧
    partitionIntoCliquesMonopolarDec (bitEncode wheel) = false := by
  have hw : WellFormed wheel := by unfold WellFormed; decide
  have hf : PartitionIntoCliquesFeasible wheel := by
    refine ⟨2, le_rfl, ![0, 0, 1, 0, 1], fun j u hu v hv huv => ?_⟩
    simp only [Set.mem_ofPred_eq] at hu hv
    fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hm : ¬ IsMonopolar (Graph wheel) := by
    apply not_isMonopolar
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  refine ⟨hw, hf, ?_, ?_⟩
  · simp [PartitionIntoCliques.partitionIntoCliquesDec, bitDecode_bitEncode, hw, hf]
  · simp [partitionIntoCliquesMonopolarDec, bitDecode_bitEncode, MonopolarWellFormed, hm]

/-- Malformed: the parent's bound `0 < K` still applies. -/
example : ¬ MonopolarWellFormed (edge 0) := fun h => absurd h.1.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesMonopolarDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesMonopolarDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMonopolar
