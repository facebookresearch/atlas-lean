/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetEdgeGraphDigraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetEdgeGraphDigraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentSetEdgeGraphDigraphInstance) :
    independentSetEdgeGraphDigraphDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentSetEdgeGraphDigraphFeasible i := by
  simp [independentSetEdgeGraphDigraphDec, bitDecode_bitEncode]

/-- The digraph on one vertex with a loop. -/
private def loop1 : Digraph (Fin 1) where
  Adj _ _ := True

/-- One vertex is the edge graph of a loop: the loop is its only arc. -/
private def oneIso :
    Graph ((1, [], 1) : IndependentSetEdgeGraphDigraphInstance) ≃g digraphEdgeGraph loop1 where
  toFun _ := ⟨(0, 0), trivial⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' {a b} := by
    rw [Subsingleton.elim a b]
    simp

/-- The digraph `0 → 1 → 2`: an arc from each vertex to the next. -/
private def path3 : Digraph (Fin 3) where
  Adj u v := (v : ℕ) = u + 1

/-- The single edge `0 - 1` is the edge graph of `0 → 1 → 2`: its two arcs meet at `1`. -/
private def edgeIso :
    Graph ((2, [(0, 1)], 2) : IndependentSetEdgeGraphDigraphInstance) ≃g
      digraphEdgeGraph path3 where
  toFun i := ⟨(i.castSucc, i.succ), by simp [path3]⟩
  invFun a := ⟨a.1.1, by have h : (a.1.2 : ℕ) = a.1.1 + 1 := a.2; omega⟩
  left_inv i := by simp
  right_inv a := by
    have h : (a.1.2 : ℕ) = a.1.1 + 1 := a.2
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega)))
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> simp [digraphEdgeGraph, Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts one vertex with bound `1`. -/
example : independentSetEdgeGraphDigraphDec
    (bitEncode ((1, [], 1) : IndependentSetEdgeGraphDigraphInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, ⟨1, loop1, ⟨oneIso⟩⟩, by decide, by decide⟩,
    ⟨Finset.univ, by simp, fun a _ b _ h => absurd (Subsingleton.elim a b) h⟩⟩

/-- It rejects the single edge with bound `2`, a well-formed edge graph whose two vertices are
adjacent. -/
example : WellFormed ((2, [(0, 1)], 2) : IndependentSetEdgeGraphDigraphInstance) ∧
    independentSetEdgeGraphDigraphDec
      (bitEncode ((2, [(0, 1)], 2) : IndependentSetEdgeGraphDigraphInstance)) = false := by
  have hinf : ¬ IndependentSetEdgeGraphDigraphFeasible
      ((2, [(0, 1)], 2) : IndependentSetEdgeGraphDigraphInstance) := by
    rintro ⟨s, hs, hind⟩
    have hu : s = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hs)
    have := hind (by simp [hu] : (0 : Fin 2) ∈ (s : Set (Fin 2)))
      (by simp [hu] : (1 : Fin 2) ∈ (s : Set (Fin 2))) (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨⟨by decide, ⟨3, path3, ⟨edgeIso⟩⟩, by decide, by decide⟩, by
    simp [independentSetEdgeGraphDigraphDec, bitDecode_bitEncode, hinf]⟩

/-- It rejects a malformed feasible instance: with bound `0` the empty set is independent, and
only the requirement `0 < K` rejects it. -/
example :
    IndependentSetEdgeGraphDigraphFeasible ((1, [], 0) : IndependentSetEdgeGraphDigraphInstance) ∧
    independentSetEdgeGraphDigraphDec
      (bitEncode ((1, [], 0) : IndependentSetEdgeGraphDigraphInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 0) : IndependentSetEdgeGraphDigraphInstance) := fun h =>
    absurd h.2.2.1 (by decide)
  exact ⟨⟨∅, by simp, by simp⟩, by
    simp [independentSetEdgeGraphDigraphDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : IndependentSetEdgeGraphDigraphInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentSetEdgeGraphDigraphDec [true] = false := by
  have h : bitDecode (α := IndependentSetEdgeGraphDigraphInstance) [true] = none := rfl
  simp [independentSetEdgeGraphDigraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetEdgeGraphDigraph
