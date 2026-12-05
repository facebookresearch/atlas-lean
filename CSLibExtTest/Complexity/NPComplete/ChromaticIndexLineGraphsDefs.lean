/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    chromaticIndexLineGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeColoringFeasible i := by
  simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode]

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
      (Graph ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) := by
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
        simp only [Equiv.coe_fn_mk, SimpleGraph.lineGraph_adj_iff_exists, Graph,
          Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        fin_cases a <;> fin_cases b <;> simp [Sym2.mem_iff] }

/-- The claw `K_{1,3}` is not a line graph: in `L(H)` its center would be an edge whose two
endpoints are shared by its three leaves, so two leaves would share an endpoint and be
adjacent. -/
private theorem claw_not_isLineGraph :
    ¬ MetaMathlibExt.SimpleGraph.IsLineGraph
      (Graph ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance)) := by
  rintro ⟨k, H, ⟨e⟩⟩
  have hadj : ∀ u v : Fin 4,
      (Graph ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance)).Adj u v ↔
        u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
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

/-- The path `0 - 1 - 2` is a line graph whose two edges meet at `1`; two colors suffice and
it is accepted. -/
example : chromaticIndexLineGraphsDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, by decide, p3_isLineGraph⟩
  have hf : EdgeColoringFeasible (3, [(0, 1), (1, 2)], 2) := ⟨[0, 1], rfl, by decide, by decide⟩
  simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode, hw, hf]

/-- With one color the path is a well-formed line-graph instance whose two edges meet: the
decision problem rejects it. -/
example : chromaticIndexLineGraphsDec
    (bitEncode ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, by decide, p3_isLineGraph⟩
  have hf : ¬ EdgeColoringFeasible (3, [(0, 1), (1, 2)], 1) := by
    rintro ⟨c, hlen, hlt, hconf⟩
    rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
    have hx := hlt x (by simp)
    have hy := hlt y (by simp)
    dsimp only at hx hy
    exact hconf 0 (by decide) 1 (by decide) (by decide) (by decide) (by simp; omega)
  simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The claw has a 3-edge-coloring, but it is not a line graph: the line-graph clause rejects
it. -/
example : EdgeColoringFeasible (4, [(0, 1), (0, 2), (0, 3)], 3) ∧
    chromaticIndexLineGraphsDec
      (bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance) :=
    fun h => claw_not_isLineGraph h.2.2
  exact ⟨⟨[0, 1, 2], rfl, by decide, by decide⟩,
    by simp [chromaticIndexLineGraphsDec, bitDecode_bitEncode, hw]⟩

/-- The empty instance with `K = 0` is feasible, but the instance must have `0 < K`. -/
example : EdgeColoringFeasible (0, [], 0) ∧ ¬ WellFormed ((0, [], 0) : EdgeColoringInstance) :=
  ⟨⟨[], rfl, by simp, by simp⟩, fun h => absurd h.2.1 (by decide)⟩

/-- An endpoint outside the vertex set is malformed for the underlying instance. -/
example : ¬ WellFormed ((2, [(0, 2)], 1) : EdgeColoringInstance) := fun h =>
  absurd h.1 (by unfold EdgeColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticIndexLineGraphsDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [chromaticIndexLineGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs
