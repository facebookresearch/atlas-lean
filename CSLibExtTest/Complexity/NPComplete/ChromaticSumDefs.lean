/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticSumDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticSum

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    chromaticSumDec (bitEncode i) = true ↔ WellFormed i ∧ ChromaticSumFeasible i := by
  simp [chromaticSumDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj (K : ℕ) : (Graph (edge K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Colors `1` and `2` on the two ends of the edge sum to `3`. -/
private theorem edge_three_feasible : ChromaticSumFeasible (edge 3) := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) + 1, by omega⟩) fun {u v} h huv => ?_, ?_⟩
  · exact h.ne (Fin.ext (by simpa using congrArg PNat.val huv))
  · decide

/-- The ends of the edge get different positive colors, so their sum is at least `1 + 2 = 3`. -/
private theorem edge_two_infeasible : ¬ ChromaticSumFeasible (edge 2) := by
  rintro ⟨c, hsum⟩
  have hne : (c 0 : ℕ) ≠ c 1 := fun h => c.valid (edge_adj 2) (PNat.coe_injective h)
  have h0 := (c 0).pos
  have h1 := (c 1).pos
  change ∑ v : Fin 2, (c v : ℕ) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  omega

/-- The decision problem accepts the encoding of `edge 3`. -/
example : chromaticSumDec (bitEncode (edge 3)) = true := by
  have hw : WellFormed (edge 3) := ⟨by unfold GraphColoring.WellFormed; decide, by decide⟩
  simp [chromaticSumDec, bitDecode_bitEncode, hw, edge_three_feasible]

/-- It rejects the encoding of the well-formed instance `edge 2`. -/
example : WellFormed (edge 2) ∧ chromaticSumDec (bitEncode (edge 2)) = false :=
  ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide⟩, by
    simp [chromaticSumDec, bitDecode_bitEncode, edge_two_infeasible]⟩

/-- Colors are positive: even a single isolated vertex adds at least `1`, so bound `0` fails. -/
example : ¬ ChromaticSumFeasible ((1, [], 0) : GraphColoringInstance) := by
  rintro ⟨c, hsum⟩
  have := (c 0).pos
  change ∑ v : Fin 1, (c v : ℕ) ≤ 0 at hsum
  rw [Fin.sum_univ_one] at hsum
  omega

/-- Malformed: the bound `0`. With no vertices the empty coloring has sum `0`, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : ChromaticSumFeasible ((0, [], 0) : GraphColoringInstance) ∧
    chromaticSumDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 0) : GraphColoringInstance) := fun h => absurd h.2 (by decide)
  exact ⟨⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0, by simp⟩, by
    simp [chromaticSumDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a self-loop. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : GraphColoringInstance) :=
  fun h => absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticSumDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticSumDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticSum
