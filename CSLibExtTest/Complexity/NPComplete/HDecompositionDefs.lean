/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HDecompositionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HDecomposition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (m : ℕ) (hs : List (ℕ × ℕ)) (i : HDecompositionInstance) :
    hDecompositionDec m hs (bitEncode i) = true ↔ WellFormed i ∧ HDecompositionFeasible m hs i := by
  simp [hDecompositionDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A repeated pattern edge is not a valid pattern. -/
example : ¬ ValidPattern 2 [(0, 1), (0, 1)] := fun h => absurd h.1.1 (by decide)

/-- With the pattern `K_3`, the triangle is one copy of itself and covers its edges once: the
decision problem accepts. -/
example : hDecompositionDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : HDecompositionInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : HDecompositionInstance) :=
      by unfold WellFormed; decide
  have hf : HDecompositionFeasible 3 [(0, 1), (1, 2), (0, 2)] ((3, [(0, 1), (1, 2), (0,
      2)]) : HDecompositionInstance) := by
    refine ⟨1, fun _ => SimpleGraph.Copy.id _, fun e he => ⟨0, ⟨e, he, congrFun Sym2.map_id e⟩,
      fun j _ => Subsingleton.elim _ _⟩⟩
  simp [hDecompositionDec, bitDecode_bitEncode, hw, hf]

/-- A graph without edges is decomposed by no copies at all: the decision problem accepts it for
any pattern. -/
example : hDecompositionDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((3,
    []) : HDecompositionInstance)) = true := by
  have hw : WellFormed ((3, []) : HDecompositionInstance) := by unfold WellFormed; decide
  have hf : HDecompositionFeasible 3 [(0, 1), (1, 2), (0, 2)] ((3, []) : HDecompositionInstance) :=
    ⟨0, fun j => j.elim0, fun e he => by
      induction e using Sym2.ind with
      | _ a b => simp [Graph, edgeGraph_adj] at he⟩
  simp [hDecompositionDec, bitDecode_bitEncode, hw, hf]

/-- With the pattern `K_3`, the path `0 - 1 - 2` has no triangle, so its edge `0 1` lies in no
copy: the decision problem rejects. -/
example : WellFormed ((3, [(0, 1), (1, 2)]) : HDecompositionInstance) ∧
    hDecompositionDec 3 [(0, 1), (1, 2), (0, 2)] (bitEncode ((3, [(0, 1), (1,
        2)]) : HDecompositionInstance)) = false := by
  have hf : ¬ HDecompositionFeasible 3 [(0, 1), (1, 2), (0, 2)] ((3, [(0, 1), (1,
      2)]) : HDecompositionInstance) := by
    rintro ⟨k, f, h⟩
    have he : s((0 : Fin 3), 1) ∈ (Graph ((3, [(0, 1), (1,
        2)]) : HDecompositionInstance)).edgeSet :=
      (edgeGraph_adj _ _ _ _).2 (by decide)
    obtain ⟨j, -, -⟩ := h _ he
    let : DecidableRel (Pattern 3 [(0, 1), (1, 2), (0, 2)]).Adj := fun u v =>
      decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
    let : DecidableRel (Graph ((3, [(0, 1), (1, 2)]) : HDecompositionInstance)).Adj := fun u v =>
      decidable_of_iff _ (edgeGraph_adj _ _ u v).symm
    have key : ∀ g : Fin 3 → Fin 3, ¬ ∀ a b, (Pattern 3 [(0, 1), (1, 2), (0, 2)]).Adj a b →
        (Graph ((3, [(0, 1), (1, 2)]) : HDecompositionInstance)).Adj (g a) (g b) := by decide
    exact key (f j) fun a b hab => (f j).toHom.map_adj hab
  exact ⟨by unfold WellFormed; decide, by simp [hDecompositionDec, bitDecode_bitEncode, hf]⟩

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0, 1)]) : HDecompositionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hDecompositionDec 3 [(0, 1), (1, 2), (0, 2)] [true] = false := by
  have h : bitDecode (α := HDecompositionInstance) [true] = none := rfl
  simp [hDecompositionDec, h]

end MetaMathlibExt.Complexity.NPComplete.HDecomposition
