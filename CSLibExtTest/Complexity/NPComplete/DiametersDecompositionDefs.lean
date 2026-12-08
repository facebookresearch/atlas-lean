/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DiametersDecompositionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    diametersDecompositionDec (bitEncode i) = true ↔
      WellFormed i ∧ DiametersDecompositionFeasible i := by
  simp [diametersDecompositionDec, bitDecode_bitEncode]

/-- A graph without edges on `n` vertices is `⊥`. -/
private theorem graph_nil (n K : ℕ) : Graph ((n, [], K) : GraphColoringInstance) = ⊥ := by
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- With at most one vertex, `⊥` splits into two copies of `⊥` of diameter `0`. -/
private theorem small_feasible (n K : ℕ) (hn : n ≤ 1) :
    DiametersDecompositionFeasible ((n, [], K) : GraphColoringInstance) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  refine ⟨⊥, ⊥, by rw [graph_nil, bot_sup_eq], disjoint_bot_left, rfl, ?_⟩
  rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
  exact bot_le

/-- The decision problem accepts one vertex with bound `1`. -/
example : diametersDecompositionDec (bitEncode ((1, [], 1) : GraphColoringInstance)) = true := by
  have hw : WellFormed ((1, [], 1) : GraphColoringInstance) := by
    unfold WellFormed GraphColoring.WellFormed; decide
  simp [diametersDecompositionDec, bitDecode_bitEncode, hw, small_feasible 1 1 le_rfl]

/-- A connected graph on two vertices contains the edge between them. -/
private theorem connected_two_adj {F : SimpleGraph (Fin 2)} (h : F.Connected) : F.Adj 0 1 := by
  obtain ⟨p⟩ := h.preconnected 0 1
  cases p with
  | cons ha q =>
    rename_i w
    fin_cases w
    · exact absurd ha (F.irrefl)
    · exact ha

/-- An edge cannot split into two parts of equal finite diameter: both parts would be
connected and so would both contain the edge. -/
private theorem edge_infeasible :
    ¬ DiametersDecompositionFeasible ((2, [(0, 1)], 5) : GraphColoringInstance) := by
  rintro ⟨F₁, F₂, -, hdisj, heq, hle⟩
  have hne₁ : F₁.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hne₂ : F₂.ediam ≠ ⊤ := heq ▸ hne₁
  have a₁ := connected_two_adj (SimpleGraph.connected_iff_ediam_ne_top.mpr hne₁)
  have a₂ := connected_two_adj (SimpleGraph.connected_iff_ediam_ne_top.mpr hne₂)
  have hinf : F₁ ⊓ F₂ = ⊥ := hdisj.eq_bot
  have : (F₁ ⊓ F₂).Adj 0 1 := ⟨a₁, a₂⟩
  rw [hinf] at this
  exact this

/-- The decision problem rejects the well-formed edge. -/
example : WellFormed ((2, [(0, 1)], 5) : GraphColoringInstance) ∧
    diametersDecompositionDec (bitEncode ((2, [(0, 1)], 5) : GraphColoringInstance)) = false := by
  refine ⟨by unfold WellFormed GraphColoring.WellFormed; decide, ?_⟩
  simp [diametersDecompositionDec, bitDecode_bitEncode, edge_infeasible]

/-- The empty graph splits into two empty graphs of diameter `0`, but `0 < n` is required. -/
example : DiametersDecompositionFeasible ((0, [], 1) : GraphColoringInstance) ∧
    ¬ WellFormed ((0, [], 1) : GraphColoringInstance) :=
  ⟨small_feasible 0 1 (by decide), by unfold WellFormed GraphColoring.WellFormed; decide⟩

/-- One vertex meets the bound `0`, but `0 < K` is required. -/
example : DiametersDecompositionFeasible ((1, [], 0) : GraphColoringInstance) ∧
    ¬ WellFormed ((1, [], 0) : GraphColoringInstance) :=
  ⟨small_feasible 1 0 le_rfl, by unfold WellFormed GraphColoring.WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : diametersDecompositionDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [diametersDecompositionDec, h]

end MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
