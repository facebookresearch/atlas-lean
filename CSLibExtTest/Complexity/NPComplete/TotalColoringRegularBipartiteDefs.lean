/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TotalColoring (TotalColoringInstance Graph TotalColoringFeasible)

/-- A single edge `{0, 1}` with two colors. -/
private abbrev edge : TotalColoringInstance := (2, [(0, 1)], 2)

/-- One vertex and no edges, with one color. -/
private abbrev point : TotalColoringInstance := (1, [], 1)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : TotalColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

private theorem edge_graph : Graph edge = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem point_graph : Graph point = ⊥ := by
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A single edge is 1-regular and bipartite with two colors: well formed for `k = 1`. -/
private theorem edge_wellFormed : WellFormed 1 edge := by
  refine ⟨by unfold TotalColoring.WellFormed; decide, rfl, by decide, ?_,
    (Graph edge).colorable_of_fintype⟩
  rw [edge_graph]
  have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 2)
  simp only [Fintype.card_fin] at h
  convert h

/-- A total coloring of a single edge needs three colors, so for `k = 1` the single edge is a
well-formed no-instance. -/
example : WellFormed 1 edge ∧ totalColoringRegularBipartiteDec 1 (bitEncode edge) = false := by
  have hf : ¬ TotalColoringFeasible edge := by
    rintro ⟨cv, ce, h⟩
    have hadj : (Graph edge).Adj 0 1 := by rw [edge_graph]; decide
    let e : (Graph edge).edgeSet := ⟨s(0, 1), hadj⟩
    have h0 := h e 0 (Sym2.mem_mk_left _ _)
    have h1 := h e 1 (Sym2.mem_mk_right _ _)
    have key : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c ≠ b → False := by decide
    exact key _ _ _ (cv.valid hadj) h0 h1
  exact ⟨edge_wellFormed, by simp [totalColoringRegularBipartiteDec, bitDecode_bitEncode, hf]⟩

/-- One vertex is 0-regular and bipartite, and one color colors it: accepted for `k = 0`. -/
example : totalColoringRegularBipartiteDec 0 (bitEncode point) = true := by
  have noEdge : ∀ x : (Graph point).edgeSet, False := fun x => by
    obtain ⟨e, he⟩ := x
    induction e using Sym2.ind with
    | _ u v => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at he
  have hw : WellFormed 0 point := by
    refine ⟨by unfold TotalColoring.WellFormed; decide, rfl, by decide, ?_,
      (Graph point).colorable_of_fintype.mono (by simp)⟩
    rw [point_graph]
    intro v
    simp
  have hf : TotalColoringFeasible point :=
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by rw [point_graph] at h; simp at h,
      SimpleGraph.Coloring.mk (fun _ => 0) fun {a} => (noEdge a).elim,
      fun x => (noEdge x).elim⟩
  simp [totalColoringRegularBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- Mathlib counts the empty graph as `k`-regular; the clause `0 < n` rejects it. -/
example : ¬ WellFormed 0 ((0, [], 1) : TotalColoringInstance) := fun h =>
  absurd h.2.2.1 (by decide)

/-- The triangle is 2-regular but not bipartite, so it is malformed for `k = 2`. -/
example : ¬ WellFormed 2 triangle := by
  rintro ⟨-, -, -, -, h⟩
  have hc := SimpleGraph.Colorable.cliqueFree (m := 3) h (by decide)
  rw [triangle_graph] at hc
  exact hc Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The number of colors must be `k + 1`. -/
example : ¬ WellFormed 1 ((2, [(0, 1)], 3) : TotalColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

open Classical in
/-- One vertex is nonempty and bipartite with the right number of colors for `k = 1`, but its
degree is `0`, not `1`: the regularity clause alone rejects it. -/
example : TotalColoring.WellFormed ((1, [], 2) : TotalColoringInstance) ∧
    (Graph ((1, [], 2) : TotalColoringInstance)).IsBipartite ∧
    ¬ WellFormed 1 ((1, [], 2) : TotalColoringInstance) := by
  have hbot : ∀ u v : Fin 1, ¬ (Graph ((1, [], 2) : TotalColoringInstance)).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold TotalColoring.WellFormed; decide,
    (Graph ((1, [], 2) : TotalColoringInstance)).colorable_of_fintype.mono (by simp), ?_⟩
  rintro ⟨-, -, -, h, -⟩
  have hd := h 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hd
  exact hbot 0 w ((SimpleGraph.mem_neighborFinset _ _ _).1 (hw ▸ Finset.mem_singleton_self w))

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : totalColoringRegularBipartiteDec 3 [true] = false := by
  have h : bitDecode (α := TotalColoringInstance) [true] = none := rfl
  simp [totalColoringRegularBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
