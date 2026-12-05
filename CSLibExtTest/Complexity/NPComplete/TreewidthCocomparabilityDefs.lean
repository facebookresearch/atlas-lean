/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich (IsComparabilityGraph)

/-- A single edge `{0, 1}` with the bound `K`. -/
private abbrev edge (K : ℕ) : TreewidthInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with the bound `K`. -/
private abbrev triangle (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A complete graph on `n` vertices has treewidth at most `K` exactly when `n ≤ K + 1`. -/
private theorem top_feasible_iff {i : TreewidthInstance} (h : Graph i = ⊤) :
    TreewidthFeasible i ↔ i.1 ≤ i.2.2 + 1 := by
  rw [treewidthFeasible_iff, h, SimpleGraph.hasTreewidthAtMost_top_iff, Fintype.card_fin]

/-- The cycle `0 - 1 - 2 - 3 - 4 - 0` with the bound `K`. Its complement is the cycle
`0 - 2 - 4 - 1 - 3 - 0`. -/
private abbrev c5 (K : ℕ) : TreewidthInstance := (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], K)

/-- The graph with no edges is a comparability graph, for the empty order. -/
private theorem bot_isComparabilityGraph {n : ℕ} :
    IsComparabilityGraph (⊥ : SimpleGraph (Fin n)) :=
  ⟨fun _ _ => False, { irrefl := fun _ h => h, trans := fun _ _ _ h _ => h }, by simp⟩

/-- In a transitive orientation, two consecutive edges `a b`, `b c` of a path with `a`, `c`
non-adjacent point in opposite directions. -/
private theorem opposite {V : Type*} {H : SimpleGraph V} {r : V → V → Prop} [IsTrans V r]
    (hr : ∀ u v, H.Adj u v ↔ r u v ∨ r v u) {a b c : V} (hac : ¬ H.Adj a c) :
    ¬ (r a b ∧ r b c) ∧ ¬ (r b a ∧ r c b) :=
  ⟨fun ⟨h₁, h₂⟩ => hac ((hr a c).2 (Or.inl (_root_.trans h₁ h₂))),
    fun ⟨h₁, h₂⟩ => hac ((hr a c).2 (Or.inr (_root_.trans h₂ h₁)))⟩

/-- The complement of the 5-cycle is a 5-cycle, which is not a comparability graph: along an odd
cycle the edge directions cannot alternate. -/
private theorem c5_not_cocomparability : ¬ IsComparabilityGraph (Graph (c5 0))ᶜ := by
  rintro ⟨r, hs, hr⟩
  have := hs.toIsTrans
  have hadj : ∀ u v : Fin 5, (Graph (c5 0))ᶜ.Adj u v ↔ u ≠ v ∧ ¬ (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])) := fun u v => by
    rw [SimpleGraph.compl_adj]
    exact Iff.rfl
  have e : ∀ u v : Fin 5, (Graph (c5 0))ᶜ.Adj u v → r u v ∨ r v u := fun u v h => (hr u v).1 h
  have n : ∀ u v : Fin 5, ¬ (u ≠ v ∧ ¬ (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]))) →
      ¬ (Graph (c5 0))ᶜ.Adj u v := fun u v h h' => h ((hadj u v).1 h')
  have h02 := e 0 2 ((hadj 0 2).2 (by decide))
  have h24 := e 2 4 ((hadj 2 4).2 (by decide))
  have h41 := e 4 1 ((hadj 4 1).2 (by decide))
  have h13 := e 1 3 ((hadj 1 3).2 (by decide))
  have h30 := e 3 0 ((hadj 3 0).2 (by decide))
  have o0 := opposite (b := 2) hr (n 0 4 (by decide))
  have o1 := opposite (b := 4) hr (n 2 1 (by decide))
  have o2 := opposite (b := 1) hr (n 4 3 (by decide))
  have o3 := opposite (b := 3) hr (n 1 0 (by decide))
  have o4 := opposite (b := 0) hr (n 3 2 (by decide))
  rcases h02 with a | a <;> rcases h24 with b | b <;> rcases h41 with c | c <;>
    rcases h13 with d | d <;> rcases h30 with f | f <;>
    first
    | exact o0.1 ⟨a, b⟩ | exact o0.2 ⟨a, b⟩ | exact o1.1 ⟨b, c⟩ | exact o1.2 ⟨b, c⟩
    | exact o2.1 ⟨c, d⟩ | exact o2.2 ⟨c, d⟩ | exact o3.1 ⟨d, f⟩ | exact o3.2 ⟨d, f⟩
    | exact o4.1 ⟨f, a⟩ | exact o4.2 ⟨f, a⟩

/-- The triangle is a cocomparability graph (its complement has no edges) and has treewidth
`2`: accepted with the bound `2`. -/
example : treewidthCocomparabilityDec (bitEncode (triangle 2)) = true := by
  have hw : CocomparabilityWellFormed (triangle 2) := by
    refine ⟨by unfold WellFormed; decide, ?_⟩
    rw [triangle_graph, compl_top]
    exact bot_isComparabilityGraph
  have hf : TreewidthFeasible (triangle 2) := (top_feasible_iff (triangle_graph 2)).2 (by decide)
  simp [treewidthCocomparabilityDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `1` the triangle is a well-formed no-instance. -/
example : treewidthCocomparabilityDec (bitEncode (triangle 1)) = false := by
  have hf : ¬ TreewidthFeasible (triangle 1) := by rw [top_feasible_iff (triangle_graph 1)]; decide
  simp [treewidthCocomparabilityDec, bitDecode_bitEncode, hf]

/-- The 5-cycle is not a cocomparability graph. -/
example : ¬ CocomparabilityWellFormed (c5 2) := fun h => c5_not_cocomparability h.2

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthCocomparabilityDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthCocomparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
