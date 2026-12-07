/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeChordalBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ SteinerTreeFeasible (toEdgeBudget i) := by
  simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode]

/-- A vertex with no neighbour is reachable only from itself. -/
private theorem not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hb : ∀ x, ¬ G.Adj b x) : ¬ G.Reachable a b := by
  rintro ⟨p⟩
  have key : ∀ q : G.Walk b a, False := fun q => by
    cases q with
    | nil => exact hab rfl
    | cons h _ => exact hb _ h
  exact key p.reverse

/-- The path `0 - 1 - 2` with unit weights, terminals `0` and `2`, and budget `K`. -/
private abbrev path (K : ℕ) : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1)], [0, 2], K)

/-- Both edges of the path join its two terminals at cost `2`. -/
private theorem path_feasible : SteinerTreeFeasible (path 2) := by
  refine ⟨[(0, 1, 1), (1, 2, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
  have h01 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 0 1 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph (path 2) [(0, 1, 1), (1, 2, 1)]).Adj 1 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact .refl _

/-- With budget `1` at most one unit edge is kept, which leaves `0` or `2` isolated. -/
private theorem path_not_feasible : ¬ SteinerTreeFeasible (path 1) := by
  rintro ⟨T, hT, hw, -, hr⟩
  have h := hr 0 (by simp) (by decide) 2 (by simp) (by decide)
  have hm : T ∈ ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists := List.mem_sublists.2 hT
  rw [show ([(0, 1, 1), (1, 2, 1)] : List (ℕ × ℕ × ℕ)).sublists =
    [[], [(0, 1, 1)], [(1, 2, 1)], [(0, 1, 1), (1, 2, 1)]] from rfl] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h
  · exact not_reachable_of_isolated (by decide) (fun x => by
      fin_cases x <;> simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]) h.symm
  · exact absurd hw (by decide)

/-- The path with weight `w` on both edges, terminals `0` and `2`, and budget `K`. -/
private abbrev pathW (w K : ℕ) : SteinerTreeInstance := (3, [(0, 1, w), (1, 2, w)], [0, 2], K)

/-- Both edges of the weighted path join its terminals when the budget covers them. -/
private theorem pathW_feasible (w K : ℕ) (h : w + w ≤ K) : SteinerTreeFeasible (pathW w K) := by
  refine ⟨[(0, 1, w), (1, 2, w)], List.Sublist.refl _, by simpa using h, by simp, ?_⟩
  have h01 : (SteinerTree.Graph (pathW w K) [(0, 1, w), (1, 2, w)]).Adj 0 1 := by
    show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph (pathW w K) [(0, 1, w), (1, 2, w)]).Adj 1 2 := by
    show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).symm
  · exact .refl _

/-- A single terminal needs no edge. -/
private theorem one_terminal_feasible (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (K : ℕ) (hn : 0 < n) :
    SteinerTreeFeasible ((n, E, [0], K) : SteinerTreeInstance) := by
  refine ⟨[], List.nil_sublist _, by simp, by simpa using hn, fun a ha _ b hb _ => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  subst ha hb
  exact .refl _

/-- With no vertices and no terminals every condition holds vacuously. -/
private theorem empty_feasible (K : ℕ) :
    SteinerTreeFeasible ((0, [], [], K) : SteinerTreeInstance) :=
  ⟨[], List.Sublist.slnil, by simp, by simp, by simp⟩

/-- The path `0 - 1 - 2` is bipartite: color the middle vertex apart. -/
private theorem p3_isBipartite : (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => if (v : ℕ) = 1 then 1 else 0) fun {u v} h => by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all⟩

/-- The triangle is not bipartite: its three pairwise adjacent vertices need three colors. -/
private theorem k3_not_isBipartite : ¬ (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0,
    2)]).IsBipartite := by
  rintro ⟨c⟩
  have hv : ∀ u v : Fin 3, u ≠ v → c u ≠ c v := fun u v huv => c.valid (by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> simp_all)
  have hodd : ∀ f : Fin 3 → Fin 2, ¬ (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2) := by decide
  exact hodd (fun v => c v) ⟨hv 0 1 (by decide), hv 1 2 (by decide), hv 0 2 (by decide)⟩

/-- The triangle with unit weights, terminals `0` and `2`, and budget `1`: the edge `{0, 2}`
joins the terminals. -/
private abbrev tri : SteinerTreeInstance := (3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 2], 1)

/-- The edge `{0, 2}` alone joins the triangle's terminals within budget `1`. -/
private theorem tri_feasible : SteinerTreeFeasible tri := by
  refine ⟨[(0, 2, 1)], by decide, by decide, by decide, ?_⟩
  have h02 : (SteinerTree.Graph tri [(0, 2, 1)]).Adj 0 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact h02.reachable
  · exact h02.reachable.symm
  · exact .refl _

/-- A cycle in a graph on three vertices has length at most `3`: its vertices do not repeat. -/
private theorem fin3_short {G : SimpleGraph (Fin 3)} {v : Fin 3} (c : G.Walk v v)
    (hc : c.IsCycle) : c.length ≤ 3 := by
  have h := hc.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support] at h
  simpa using h

/-- The parent instance keeps everything but lowers the budget by one. -/
example : toEdgeBudget (path 3) = path 2 ∧ toEdgeBudget (path 1) = path 0 := ⟨rfl, rfl⟩

/-- A tree on the three vertices of the path has two edges, within the vertex budget `3`:
accepted. -/
example : steinerTreeChordalBipartiteDec (bitEncode (path 3)) = true := by
  have hw : WellFormed (path 3) := ⟨by unfold SteinerTree.WellFormed; decide,
      by decide, ⟨p3_isBipartite, fun v c hc h6 => absurd (fin3_short c hc) (by omega)⟩,
      by decide, by decide⟩
  have hf : SteinerTreeFeasible (toEdgeBudget (path 3)) := path_feasible
  simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- The budget counts vertices: budget `2` leaves one edge, which cannot join the terminals,
although the parent problem accepts budget `2` for these unit edges. -/
example : WellFormed (path 2) ∧ SteinerTreeFeasible (path 2) ∧
    steinerTreeChordalBipartiteDec (bitEncode (path 2)) = false := by
  have hf : ¬ SteinerTreeFeasible (toEdgeBudget (path 2)) := path_not_feasible
  exact ⟨⟨by unfold SteinerTree.WellFormed; decide,
      by decide, ⟨p3_isBipartite, fun v c hc h6 => absurd (fin3_short c hc) (by omega)⟩,
      by decide, by decide⟩, path_feasible,
          by simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hf]⟩

/-- The triangle is joined by one edge within vertex budget `2`, but it is not bipartite:
rejected. -/
example : SteinerTreeFeasible (toEdgeBudget
      ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 2], 2) : SteinerTreeInstance)) ∧
    steinerTreeChordalBipartiteDec
      (bitEncode ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 2], 2) : SteinerTreeInstance)) =
      false := by
  have hw : ¬ WellFormed ((3, [(0, 1, 1), (1, 2, 1), (0, 2, 1)], [0, 2], 2) :
      SteinerTreeInstance) := fun h => k3_not_isBipartite h.2.2.1.1
  exact ⟨tri_feasible, by simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Edges of weight `2` are malformed, although the parent instance with budget `4` joins the
terminals. -/
example : SteinerTreeFeasible (toEdgeBudget (pathW 2 5)) ∧
    steinerTreeChordalBipartiteDec (bitEncode (pathW 2 5)) = false := by
  have hw : ¬ WellFormed (pathW 2 5) := fun h => absurd (h.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide),
      by simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible (toEdgeBudget ((1, [], [0], 0) : SteinerTreeInstance)) ∧
    steinerTreeChordalBipartiteDec (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.2 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every condition holds vacuously, but an empty graph is malformed. -/
example : SteinerTreeFeasible (toEdgeBudget ((0, [], [], 1) : SteinerTreeInstance)) ∧
    steinerTreeChordalBipartiteDec (bitEncode ((0, [], [], 1) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 1) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  exact ⟨empty_feasible 0, by simp [steinerTreeChordalBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeChordalBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
