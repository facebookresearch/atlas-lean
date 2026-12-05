/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeBipartiteTerminalSideDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartiteTerminalSide

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeBipartiteTerminalSideDec (bitEncode i) = true ↔
      WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode]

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

/-- The path's two unit edges join its terminals within budget `2`: accepted. -/
example : steinerTreeBipartiteTerminalSideDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := ⟨⟨by unfold SteinerTree.WellFormed; decide,
      by decide, p3_isBipartite, by decide, by decide⟩, by decide⟩
  simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw, path_feasible]

/-- With budget `1` one edge cannot join the terminals: the well-formed instance is rejected. -/
example : WellFormed (path 1) ∧ steinerTreeBipartiteTerminalSideDec (bitEncode (path 1)) = false :=
  ⟨⟨⟨by unfold SteinerTree.WellFormed; decide, by decide, p3_isBipartite, by decide, by decide⟩,
      by decide⟩,
          by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The triangle is joined within budget `1`, but it is not bipartite: rejected. -/
example : SteinerTreeFeasible tri ∧
    steinerTreeBipartiteTerminalSideDec (bitEncode tri) = false := by
  have hw : ¬ WellFormed tri := fun h => k3_not_isBipartite h.1.2.2.1
  exact ⟨tri_feasible, by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw]⟩

/-- With every vertex a terminal, both edges still join them within budget `2`, but the edges
then have both endpoints in `R`: rejected. -/
example : SteinerTreeFeasible ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance) ∧
    SteinerTreeBipartite.WellFormed
      ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance) ∧
    steinerTreeBipartiteTerminalSideDec
      (bitEncode ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance) :=
    fun h => absurd (h.2 _ (List.mem_cons_self ..)) (by decide)
  have h01 : (SteinerTree.Graph ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance)
      [(0, 1, 1), (1, 2, 1)]).Adj 0 1 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h12 : (SteinerTree.Graph ((3, [(0, 1, 1), (1, 2, 1)], [0, 1, 2], 2) : SteinerTreeInstance)
      [(0, 1, 1), (1, 2, 1)]).Adj 1 2 := by
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  refine ⟨⟨[(0, 1, 1), (1, 2, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩,
    ⟨by unfold SteinerTree.WellFormed; decide, by decide, p3_isBipartite, by decide, by decide⟩,
    by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw]⟩
  intro a ha _ b hb _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  first
    | exact .refl _
    | exact h01.reachable
    | exact h01.reachable.symm
    | exact h12.reachable
    | exact h12.reachable.symm
    | exact h01.reachable.trans h12.reachable
    | exact (h01.reachable.trans h12.reachable).symm

/-- Edges of weight `2` are malformed, although both edges join the terminals within budget
`4`. -/
example : SteinerTreeFeasible (pathW 2 4) ∧
    steinerTreeBipartiteTerminalSideDec (bitEncode (pathW 2 4)) = false := by
  have hw : ¬ WellFormed (pathW 2 4) := fun h => absurd (h.1.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide),
      by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible ((1, [], [0], 0) : SteinerTreeInstance) ∧
    steinerTreeBipartiteTerminalSideDec (bitEncode ((1, [], [0],
        0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.1.2.2.2.2 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every condition holds vacuously, but an empty graph is malformed. -/
example : SteinerTreeFeasible ((0, [], [], 1) : SteinerTreeInstance) ∧
    steinerTreeBipartiteTerminalSideDec (bitEncode ((0, [], [],
        1) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 1) : SteinerTreeInstance) := fun h =>
    absurd h.1.2.2.2.1 (by decide)
  exact ⟨empty_feasible 1, by simp [steinerTreeBipartiteTerminalSideDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeBipartiteTerminalSideDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeBipartiteTerminalSideDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartiteTerminalSide
