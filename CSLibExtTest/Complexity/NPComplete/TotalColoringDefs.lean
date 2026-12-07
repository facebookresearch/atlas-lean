/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A single edge `{0, 1}` with `K` colors. -/
private abbrev edge (K : ℕ) : TotalColoringInstance := (2, [(0, 1)], K)

private theorem edge_adj (K : ℕ) : (Graph (edge K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The only edge of the single-edge graph is `{0, 1}`. -/
private theorem edge_eq (K : ℕ) (x : (Graph (edge K)).edgeSet) : (x : Sym2 (Fin 2)) = s(0, 1) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at hx
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hx
    fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]

/-- With three colors, the endpoints get `0` and `1` and the edge gets `2`. -/
private theorem edge_three : TotalColoringFeasible (edge 3) := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE (by decide) v) fun {u v} h e => h.ne ?_,
    SimpleGraph.Coloring.mk (fun _ => 2) fun {a b} h =>
      absurd (Subtype.ext ((edge_eq 3 a).trans (edge_eq 3 b).symm)) h.ne, ?_⟩
  · exact Fin.ext (by simpa using congrArg Fin.val e)
  · intro e v _ h
    have hv : (v : ℕ) < 2 := v.isLt
    have h' : (2 : ℕ) = (v : ℕ) := congrArg Fin.val h
    omega

/-- Two colors are too few: the two endpoints and the edge must all get different colors. -/
private theorem edge_two : ¬ TotalColoringFeasible (edge 2) := by
  rintro ⟨cv, ce, h⟩
  let e : (Graph (edge 2)).edgeSet := ⟨s(0, 1), edge_adj 2⟩
  have h0 := h e 0 (Sym2.mem_mk_left _ _)
  have h1 := h e 1 (Sym2.mem_mk_right _ _)
  have hv := cv.valid (edge_adj 2)
  have key : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c ≠ b → False := by decide
  exact key _ _ _ hv h0 h1

/-- The decision problem accepts the single edge with three colors. -/
example : totalColoringDec (bitEncode (edge 3)) = true := by
  have hw : WellFormed (edge 3) := by unfold WellFormed; decide
  simp [totalColoringDec, bitDecode_bitEncode, hw, edge_three]

/-- The decision problem rejects the single edge with two colors, a well-formed instance. -/
example : WellFormed (edge 2) ∧ totalColoringDec (bitEncode (edge 2)) = false := by
  have hw : WellFormed (edge 2) := by unfold WellFormed; decide
  exact ⟨hw, by simp [totalColoringDec, bitDecode_bitEncode, edge_two]⟩

/-- The number of colors must be positive. -/
example : ¬ WellFormed ((1, [], 0) : TotalColoringInstance) := by
  unfold WellFormed; decide

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 3) : TotalColoringInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : totalColoringDec [true] = false := by
  have h : bitDecode (α := TotalColoringInstance) [true] = none := rfl
  simp [totalColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
