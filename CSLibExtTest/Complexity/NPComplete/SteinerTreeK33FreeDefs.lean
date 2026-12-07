/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeK33FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeK33FreeDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeK33FreeDec, bitDecode_bitEncode]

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

/-- `K₃,₃` needs six branch vertices, so a graph on three vertices has no subdivision of it. -/
private theorem fin3_noK33 (G : SimpleGraph (Fin 3)) : ¬ HasK33Subdivision G := by
  rintro ⟨a, b, P, hinj, -⟩
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- `K₃,₃` with unit weights and the single terminal `0`. -/
private abbrev k33 : SteinerTreeInstance :=
  (6, [(0, 3, 1), (0, 4, 1), (0, 5, 1), (1, 3, 1), (1, 4, 1), (1, 5, 1), (2, 3, 1), (2, 4, 1),
    (2, 5, 1)], [0], 1)

/-- `K₃,₃` is a subdivision of itself: each of its nine edges is a path between branch
vertices. -/
private theorem k33_has : HasK33Subdivision (SteinerTree.Graph k33 k33.2.1) := by
  have hadj : ∀ i j : Fin 3,
      (SteinerTree.Graph k33 k33.2.1).Adj ⟨i, by show (i : ℕ) < 6; omega⟩ ⟨j + 3,
          by show (j : ℕ) + 3 < 6; omega⟩ := by
    intro i j
    simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨fun i => ⟨i, by show (i : ℕ) < 6; omega⟩, fun j => ⟨j + 3,
      by show (j : ℕ) + 3 < 6; omega⟩, fun i j => .cons (hadj i j) .nil,
    by decide, fun i j => ?_, fun i j k l _ v hv _ => ?_⟩
  · simp [SimpleGraph.Walk.cons_isPath_iff]
    omega
  · simpa using hv

/-- The subdivision notion is the one shared with DOMINATING SET IN K₃,₃-FREE GRAPHS. -/
example : @HasK33Subdivision = @DominatingSetK33Free.HasK33Subdivision := rfl

/-- The path's two unit edges join its terminals within budget `2`: accepted. -/
example : steinerTreeK33FreeDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := ⟨by unfold SteinerTree.WellFormed; decide, by decide, by decide,
      by decide, fin3_noK33 _⟩
  simp [steinerTreeK33FreeDec, bitDecode_bitEncode, hw, path_feasible]

/-- With budget `1` one edge cannot join the terminals: the well-formed instance is rejected. -/
example : WellFormed (path 1) ∧ steinerTreeK33FreeDec (bitEncode (path 1)) = false :=
  ⟨⟨by unfold SteinerTree.WellFormed; decide, by decide, by decide, by decide, fin3_noK33 _⟩,
      by simp [steinerTreeK33FreeDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- `K₃,₃` with one terminal needs no edge, but it contains a `K₃,₃` subdivision: rejected. -/
example : SteinerTreeFeasible k33 ∧ steinerTreeK33FreeDec (bitEncode k33) = false := by
  have hw : ¬ WellFormed k33 := fun h => h.2.2.2.2 k33_has
  exact ⟨one_terminal_feasible _ _ _ (by decide),
      by simp [steinerTreeK33FreeDec, bitDecode_bitEncode, hw]⟩

/-- Edges of weight `2` are malformed, although both edges join the terminals within budget
`4`. -/
example : SteinerTreeFeasible (pathW 2 4) ∧
    steinerTreeK33FreeDec (bitEncode (pathW 2 4)) = false := by
  have hw : ¬ WellFormed (pathW 2 4) := fun h => absurd (h.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide), by simp [steinerTreeK33FreeDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible ((1, [], [0], 0) : SteinerTreeInstance) ∧
    steinerTreeK33FreeDec (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreeK33FreeDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every condition holds vacuously, but an empty graph is malformed. -/
example : SteinerTreeFeasible ((0, [], [], 1) : SteinerTreeInstance) ∧
    steinerTreeK33FreeDec (bitEncode ((0, [], [], 1) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 1) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.1 (by decide)
  exact ⟨empty_feasible 1, by simp [steinerTreeK33FreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeK33FreeDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeK33Free
