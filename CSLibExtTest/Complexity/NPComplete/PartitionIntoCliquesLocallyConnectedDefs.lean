/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesLocallyConnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesLocallyConnectedDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoCliquesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a single clique. -/
private theorem feasible_one (i : PartitionIntoCliquesInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (hK : 1 ≤ i.2.2) :
    PartitionIntoCliquesFeasible i :=
  ⟨1, hK, fun _ => 0, fun _ x _ y _ hxy => h x y hxy⟩

/-- With at most one clique, two distinct non-adjacent vertices cannot both be covered. -/
private theorem not_feasible_one (i : PartitionIntoCliquesInstance) (hK : i.2.2 ≤ 1)
    (u v : Fin i.1) (huv : u ≠ v) (hn : ¬ (Graph i).Adj u v) :
    ¬ PartitionIntoCliquesFeasible i := by
  rintro ⟨k, hk, c, hc⟩
  have e : c v = c u := Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega)
  exact hn (hc (c u) (show c u = c u from rfl) (show c v = c u from e) huv)

/-- The triangle `0 - 1 - 2 - 0` with bound `K`. -/
private abbrev tri (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- Distinct vertices of the triangle are adjacent. -/
private theorem tri_adj (K : ℕ) (u v : Fin 3) (h : u ≠ v) : (Graph (tri K)).Adj u v := by
  rw [graph_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PartitionIntoCliquesInstance := (3, [(0, 1), (1, 2)], K)

/-- The ends of the path are not adjacent, so one clique does not cover it. -/
private theorem p3_not_feasible : ¬ PartitionIntoCliquesFeasible (p3 1) :=
  not_feasible_one _ le_rfl 0 2 (by decide) (by rw [graph_adj]; decide)

/-- The claw with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev claw (K : ℕ) : PartitionIntoCliquesInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The claw is covered by the cliques `{0, 1}`, `{2}` and `{3}`. -/
private theorem claw_feasible : PartitionIntoCliquesFeasible (claw 3) := by
  refine ⟨3, le_rfl, fun v => if (v : ℕ) = 0 then 0 else ⟨(v : ℕ) - 1,
      by have h : (v : ℕ) < 4 := v.isLt; omega⟩,
    fun j x hx y hy hxy => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- A set with a vertex adjacent to all its other vertices induces a connected graph. -/
private theorem connected_of_center {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (c : Fin n)
    (hc : c ∈ S) (h : ∀ x ∈ S, x ≠ c → G.Adj c x) : (G.induce S).Connected := by
  have : Nonempty S := ⟨⟨c, hc⟩⟩
  have hr : ∀ x : S, (G.induce S).Reachable ⟨c, hc⟩ x := fun ⟨x, hx⟩ => by
    by_cases hxc : x = c
    · subst hxc; rfl
    · exact SimpleGraph.Adj.reachable (by simpa using h x hx hxc)
  exact ⟨fun x y => (hr x).symm.trans (hr y)⟩

/-- In a graph without edges, two distinct vertices are not reachable from each other. -/
private theorem not_reachable_of_no_adj {V : Type*} {G : SimpleGraph V} (h : ∀ u v, ¬ G.Adj u v)
    {a b : V} (hab : a ≠ b) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hab rfl
  | cons hadj _ => exact h _ _ hadj

/-- The diamond: `K₄` on `0, 1, 2, 3` without the edge `0 - 3`, with bound `K`. -/
private abbrev diamond (K : ℕ) : PartitionIntoCliquesInstance :=
  (4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)], K)

/-- Each neighbourhood of the triangle is an edge, so the triangle is locally connected and one
clique: accepted. -/
example : partitionIntoCliquesLocallyConnectedDec (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) := by
    refine ⟨by unfold PartitionIntoCliques.WellFormed; decide, fun v => ?_⟩
    have key : ∀ v : Fin 3, ∃ c, c ∈ (Graph (tri 1)).neighborSet v ∧
        ∀ x ∈ (Graph (tri 1)).neighborSet v, x ≠ c → (Graph (tri 1)).Adj c x := by
      intro v
      simp only [SimpleGraph.mem_neighborSet, graph_adj]
      fin_cases v
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨c, hc, h⟩ := key v
    exact connected_of_center _ _ c hc h
  simp [partitionIntoCliquesLocallyConnectedDec, bitDecode_bitEncode, hw,
    feasible_one (tri 1) (tri_adj 1) le_rfl]

/-- The diamond is locally connected (every neighbourhood has a vertex joined to the rest), but
`0` and `3` are not adjacent: the well-formed bound `1` is rejected. -/
example : WellFormed (diamond 1) ∧
    partitionIntoCliquesLocallyConnectedDec (bitEncode (diamond 1)) = false := by
  have hw : WellFormed (diamond 1) := by
    refine ⟨by unfold PartitionIntoCliques.WellFormed; decide, fun v => ?_⟩
    have key : ∀ v : Fin 4, ∃ c, c ∈ (Graph (diamond 1)).neighborSet v ∧
        ∀ x ∈ (Graph (diamond 1)).neighborSet v, x ≠ c → (Graph (diamond 1)).Adj c x := by
      intro v
      simp only [SimpleGraph.mem_neighborSet, graph_adj]
      fin_cases v
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    obtain ⟨c, hc, h⟩ := key v
    exact connected_of_center _ _ c hc h
  have hf : ¬ PartitionIntoCliquesFeasible (diamond 1) :=
    not_feasible_one _ le_rfl 0 3 (by decide) (by rw [graph_adj]; decide)
  exact ⟨hw, by simp [partitionIntoCliquesLocallyConnectedDec, bitDecode_bitEncode, hf]⟩

/-- The neighbourhood `{0, 2}` of the middle of the path has no edge, so the path is not locally
connected, although the cliques `{0, 1}` and `{2}` cover it. -/
example : PartitionIntoCliquesFeasible (p3 2) ∧
    partitionIntoCliquesLocallyConnectedDec (bitEncode (p3 2)) = false := by
  have h : ¬ WellFormed (p3 2) := by
    rintro ⟨-, hc⟩
    have h0 : (0 : Fin 3) ∈ (Graph (p3 2)).neighborSet 1 := by
      rw [SimpleGraph.mem_neighborSet, graph_adj]; decide
    have h2 : (2 : Fin 3) ∈ (Graph (p3 2)).neighborSet 1 := by
      rw [SimpleGraph.mem_neighborSet, graph_adj]; decide
    refine not_reachable_of_no_adj (fun x y hxy => ?_) (a := ⟨0, h0⟩) (b := ⟨2, h2⟩)
      (fun e => absurd (congrArg Subtype.val e) (show (0 : Fin 3) ≠ 2 by decide))
      ((hc 1).preconnected _ _)
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have hxy' : (Graph (p3 2)).Adj x y := hxy
    clear hxy
    rw [SimpleGraph.mem_neighborSet, graph_adj] at hx hy
    rw [graph_adj] at hxy'
    fin_cases x <;> fin_cases y <;> simp_all
  refine ⟨⟨2, le_rfl, fun v => if (v : ℕ) < 2 then 0 else 1, fun j x hx y hy hxy => ?_⟩,
    by simp [partitionIntoCliquesLocallyConnectedDec, bitDecode_bitEncode, h]⟩
  simp only [Set.mem_ofPred_eq] at hx hy
  rw [graph_adj]
  fin_cases x <;> fin_cases y <;> fin_cases j <;> simp_all

/-- The bound may not exceed the number of vertices. -/
example : ¬ PartitionIntoCliques.WellFormed (tri 4) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoCliquesLocallyConnectedDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesLocallyConnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected
