/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ThreeColorabilityP4BipartiteInstance) :
    threeColorabilityP4BipartiteDec (bitEncode i) = true ↔ WellFormed i ∧
        ThreeColorabilityP4BipartiteFeasible i := by
  simp [threeColorabilityP4BipartiteDec, bitDecode_bitEncode]

/-- The graph of `(n, es)` is the edge-list graph. -/
private theorem graph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    Graph (withThreeColors ((n,
        es) : ThreeColorabilityP4BipartiteInstance)) = Cslib.Complexity.Karp.edgeGraph n es := rfl

/-- An induced subgraph on fewer than four vertices has no induced `P_4`. -/
private theorem no_p4_of_card {V : Type*} [Fintype V] (G : SimpleGraph V) (h : Fintype.card V < 4) :
    ¬ (SimpleGraph.pathGraph 4).IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- A complete graph has no induced `P_4`: its ends `0, 2` would have to be adjacent. -/
private theorem no_p4_top {V : Type*} (G : SimpleGraph V) (hG : ∀ u v, u ≠ v → G.Adj u v) :
    ¬ (SimpleGraph.pathGraph 4).IsIndContained G := by
  rintro ⟨f⟩
  exact absurd (f.map_rel_iff.mp (hG _ _ (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))))
    (by rw [SimpleGraph.pathGraph_adj]; decide)

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- With `A` all the vertices, the triangle's side has three vertices and the other side none:
the triangle is `P_4`-bipartite and 3-colorable, so the decision problem accepts. -/
example : threeColorabilityP4BipartiteDec (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : ThreeColorabilityP4BipartiteInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : ThreeColorabilityP4BipartiteInstance) :=
    ⟨by unfold GraphColoring.WellFormed; decide, Set.univ, no_p4_of_card _ (by simp),
      no_p4_of_card _ (by simp)⟩
  have hf : ThreeColorabilityP4BipartiteFeasible ((3, [(0, 1), (1, 2), (0,
      2)]) : ThreeColorabilityP4BipartiteInstance) :=
    (Graph (withThreeColors ((3, [(0, 1), (1, 2), (0,
        2)]) : ThreeColorabilityP4BipartiteInstance))).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityP4BipartiteDec, bitDecode_bitEncode, hw, hf]

/-- `K_4` has no induced `P_4`, so it is `P_4`-bipartite, but it needs four colors: the decision
problem rejects it. -/
example : WellFormed ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
    3)]) : ThreeColorabilityP4BipartiteInstance) ∧
    threeColorabilityP4BipartiteDec (bitEncode ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
        3)]) : ThreeColorabilityP4BipartiteInstance)) = false := by
  have hadj : ∀ u v : Fin 4, u ≠ v →
      (Graph (withThreeColors ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2,
          3)]) : ThreeColorabilityP4BipartiteInstance))).Adj u v := fun u v huv => by
    rw [graph_eq, edgeGraph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  have hf : ¬ ThreeColorabilityP4BipartiteFeasible ((4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
      (2, 3)]) : ThreeColorabilityP4BipartiteInstance) := by
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid (hadj a b hab) he
  refine ⟨⟨by unfold GraphColoring.WellFormed; decide, Set.univ, no_p4_top _ fun u v huv =>
    hadj u v (fun e => huv (Subtype.ext e)), no_p4_of_card _ (by simp)⟩,
    by simp [threeColorabilityP4BipartiteDec, bitDecode_bitEncode, hf]⟩

/-- A repeated edge is malformed for the underlying GRAPH COLORING instance. -/
example : ¬ WellFormed ((3, [(0, 1), (0, 1)]) : ThreeColorabilityP4BipartiteInstance) := fun h =>
  absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityP4BipartiteDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilityP4BipartiteInstance) [true] = none := rfl
  simp [threeColorabilityP4BipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite
