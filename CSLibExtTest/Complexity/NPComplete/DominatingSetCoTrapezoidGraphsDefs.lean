/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphsDefs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DominatingSetInstance) :
    dominatingSetCoTrapezoidGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode]

/-- A trapezoid contains its four corners: `(a, 1)` lies on the top side. -/
example : ((0 : ℝ), (1 : ℝ)) ∈ trapezoid 0 1 2 3 :=
  subset_convexHull ℝ _ (by simp)

/-- The degenerate trapezoid with all corners at `x = a` lies in the half-plane `x ≤ a`. -/
private theorem trapezoid_le (a : ℝ) : trapezoid a a a a ⊆ {p | p.1 ≤ a} := by
  refine convexHull_min ?_ (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear a)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- The degenerate trapezoid with all corners at `x = a` lies in the half-plane `x ≥ a`. -/
private theorem trapezoid_ge (a : ℝ) : trapezoid a a a a ⊆ {p | a ≤ p.1} := by
  refine convexHull_min ?_ (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear a)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- An edge with domination bound `K`. -/
private abbrev edge (K : ℕ) : DominatingSetInstance := (2, [(0, 1)], K)

/-- Two isolated vertices with domination bound `1`. -/
private abbrev pair : DominatingSetInstance := (2, [], 1)

/-- The complement of an edge has no edges: two disjoint trapezoids at `x = 0` and `x = 1`. -/
private theorem edge_cotrapezoid (K : ℕ) : IsTrapezoidGraph (Graph (edge K))ᶜ := by
  refine ⟨fun v => (v : ℕ), fun v => (v : ℕ), fun v => (v : ℕ), fun v => (v : ℕ),
    fun v => ⟨le_rfl, le_rfl⟩, fun u v huv => iff_of_false ?_ ?_⟩
  · simp only [SimpleGraph.compl_adj, not_and, not_not]
    intro _
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  · rintro ⟨p, hu, hv⟩
    have h1 := trapezoid_le _ hu
    have h2 := trapezoid_ge _ hu
    have h3 := trapezoid_le _ hv
    have h4 := trapezoid_ge _ hv
    simp only [Set.mem_ofPred_eq] at h1 h2 h3 h4
    fin_cases u <;> fin_cases v <;> simp_all <;> linarith

/-- The complement of two isolated vertices is an edge: two equal trapezoids meet. -/
private theorem pair_cotrapezoid : IsTrapezoidGraph (Graph pair)ᶜ := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, le_rfl⟩,
    fun u v huv => iff_of_true ?_ ⟨(0, 1), subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩⟩
  exact ⟨huv, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- One endpoint dominates the edge, and the decision problem accepts it with bound `1`. -/
example : dominatingSetCoTrapezoidGraphsDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by unfold DominatingSet.WellFormed; decide, edge_cotrapezoid 1, by decide, by decide⟩
  have hf : DominatingSetFeasible (edge 1) := ⟨{0}, by decide, fun v => by
    fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩⟩
  simp [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Isolated vertices dominate only themselves, so one vertex cannot dominate two. -/
private theorem pair_infeasible : ¬ DominatingSetFeasible pair := by
  rintro ⟨S, hS, h⟩
  have mem : ∀ v, v ∈ S := fun v => by
    rcases h v with hv | ⟨u, -, hu⟩
    · exact hv
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr mem
  subst this
  exact absurd hS (by decide)

/-- The decision problem rejects the well-formed pair of isolated vertices with bound `1`. -/
example : WellFormed pair ∧ dominatingSetCoTrapezoidGraphsDec (bitEncode pair) = false :=
  ⟨⟨by unfold DominatingSet.WellFormed; decide, pair_cotrapezoid, by decide, by decide⟩,
    by simp [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode, pair_infeasible]⟩

/-- A bound above the number of vertices is feasible but violates `K ≤ n`. -/
example : DominatingSetFeasible (edge 3) ∧ ¬ WellFormed (edge 3) :=
  ⟨⟨Finset.univ, by decide, fun v => Or.inl (Finset.mem_univ v)⟩,
    fun h => absurd h.2.2.2 (by decide)⟩

/-- Malformed: the bound `0`, and an edge listed in both directions. -/
example : ¬ WellFormed (edge 0) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : DominatingSetInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide),
    fun h => absurd h.1 (by unfold DominatingSet.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetCoTrapezoidGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetCoTrapezoidGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
