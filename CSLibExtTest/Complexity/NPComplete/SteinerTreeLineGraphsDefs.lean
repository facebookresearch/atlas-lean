/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeLineGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SteinerTreeInstance) :
    steinerTreeLineGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeLineGraphsDec, bitDecode_bitEncode]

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

/-- The path `0 - 1 - 2 - 3`, whose line graph is the path on three vertices. -/
private abbrev p4 : SimpleGraph (Fin 4) :=
  Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3)]

private theorem mem_p4 (e : Sym2 (Fin 4)) :
    e ∈ p4.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- The path `0 - 1 - 2` is the line graph of the path `0 - 1 - 2 - 3`: vertex `i` is the edge
`{i, i + 1}`. -/
private theorem p3_isLineGraph :
    MetaMathlibExt.SimpleGraph.IsLineGraph
      (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]) := by
  refine ⟨4, p4, ⟨?_⟩⟩
  exact
    { toFun := fun i => if i = 0 then ⟨s(0, 1), (mem_p4 _).2 (Or.inl rfl)⟩
        else if i = 1 then ⟨s(1, 2), (mem_p4 _).2 (Or.inr (Or.inl rfl))⟩
        else ⟨s(2, 3), (mem_p4 _).2 (Or.inr (Or.inr rfl))⟩
      invFun := fun e => if e.1 = s(0, 1) then 0 else if e.1 = s(1, 2) then 1 else 2
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun ⟨e, he⟩ => by
        rcases (mem_p4 e).1 he with rfl | rfl | rfl <;> exact Subtype.ext (by simp)
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.coe_fn_mk, SimpleGraph.lineGraph_adj_iff_exists,
          Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        fin_cases a <;> fin_cases b <;> simp [Sym2.mem_iff] }

/-- The claw `K_{1,3}` is not a line graph: in `L(H)` its center would be an edge whose two
endpoints are shared by its three leaves, so two leaves would share an endpoint and be
adjacent. -/
private theorem claw_not_isLineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have hadj : ∀ u v : Fin 4,
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]).Adj u v ↔
        u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have meet : ∀ i : Fin 4, i ≠ 0 →
      ∃ v, v ∈ (e 0 : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) := fun i hi =>
    (SimpleGraph.lineGraph_adj_iff_exists.1
      (e.map_adj_iff.2 ((hadj 0 i).2 ⟨hi.symm, Or.inl rfl⟩))).2
  have apart : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hi hj hij v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    have h := e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩)
    exact ((hadj i j).1 h).2.elim hi hj
  obtain ⟨a, ha, ha1⟩ := meet 1 (by decide)
  obtain ⟨b, hb, hb2⟩ := meet 2 (by decide)
  obtain ⟨c, hc, hc3⟩ := meet 3 (by decide)
  by_cases hab : a = b
  · subst hab; exact apart 1 2 (by decide) (by decide) (by decide) a ha1 hb2
  have hz : (e 0 : Sym2 (Fin k)) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
  rw [hz, Sym2.mem_iff] at hc
  rcases hc with rfl | rfl
  · exact apart 1 3 (by decide) (by decide) (by decide) c ha1 hc3
  · exact apart 2 3 (by decide) (by decide) (by decide) c hb2 hc3


/-- The path's two unit edges join its terminals within budget `2`: accepted. -/
example : steinerTreeLineGraphsDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := ⟨by unfold SteinerTree.WellFormed; decide,
      by decide, p3_isLineGraph, by decide, by decide⟩
  simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, hw, path_feasible]

/-- With budget `1` one edge cannot join the terminals: the well-formed instance is rejected. -/
example : WellFormed (path 1) ∧ steinerTreeLineGraphsDec (bitEncode (path 1)) = false :=
  ⟨⟨by unfold SteinerTree.WellFormed; decide, by decide, p3_isLineGraph, by decide, by decide⟩,
      by simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The unit-weight claw with its centre as the only terminal needs no edge, but the claw is
not a line graph: rejected. -/
example : SteinerTreeFeasible ((4, [(0, 1, 1), (0, 2, 1), (0, 3, 1)], [0],
    1) : SteinerTreeInstance) ∧
    steinerTreeLineGraphsDec (bitEncode ((4, [(0, 1, 1), (0, 2, 1), (0, 3, 1)], [0],
        1) : SteinerTreeInstance)) =
      false := by
  have hw : ¬ WellFormed ((4, [(0, 1, 1), (0, 2, 1), (0, 3, 1)], [0], 1) : SteinerTreeInstance) :=
    fun h => claw_not_isLineGraph h.2.2.1
  exact ⟨one_terminal_feasible _ _ _ (by decide),
      by simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- Edges of weight `2` are malformed, although both edges join the terminals within budget
`4`. -/
example : SteinerTreeFeasible (pathW 2 4) ∧
    steinerTreeLineGraphsDec (bitEncode (pathW 2 4)) = false := by
  have hw : ¬ WellFormed (pathW 2 4) := fun h => absurd (h.2.1 _ (List.mem_cons_self ..))
    (by decide)
  exact ⟨pathW_feasible 2 4 (by decide),
      by simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A single terminal needs no edge, but the budget `K = 0` is malformed. -/
example : SteinerTreeFeasible ((1, [], [0], 0) : SteinerTreeInstance) ∧
    steinerTreeLineGraphsDec (bitEncode ((1, [], [0], 0) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [0], 0) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  exact ⟨one_terminal_feasible 1 [] 0 one_pos,
      by simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- With no vertices every condition holds vacuously, but an empty graph is malformed. -/
example : SteinerTreeFeasible ((0, [], [], 1) : SteinerTreeInstance) ∧
    steinerTreeLineGraphsDec (bitEncode ((0, [], [], 1) : SteinerTreeInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], [], 1) : SteinerTreeInstance) := fun h =>
    absurd h.2.2.2.2 (by decide)
  exact ⟨empty_feasible 1, by simp [steinerTreeLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : steinerTreeLineGraphsDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs
