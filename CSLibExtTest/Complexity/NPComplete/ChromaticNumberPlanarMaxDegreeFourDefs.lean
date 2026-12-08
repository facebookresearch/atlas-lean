/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    chromaticNumberPlanarMaxDegreeFourDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoringFeasible i := by
  simp [chromaticNumberPlanarMaxDegreeFourDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`; bound `K`. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle is the complete graph on three vertices. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle is drawn with its corners at `(0, 0)`, `(1, 0)` and `(0, 1)`; two different
sides meet only in their common corner. -/
private theorem top_isPlanar : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0), (0, 1)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  · intro v w x y h₁ h₂ hne p hp
    obtain ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ := hp
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      simp at h₁ h₂ hx hy hx' hy' ⊢ <;>
      first
      | exact absurd rfl hne
      | exact absurd (Set.pair_comm _ _) hne
      | (have e : p = (0, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (1, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (0, 1) := Prod.ext (by linarith) (by linarith)
         simp [e])

open Classical in
/-- Every vertex of a graph on three vertices has degree at most `2`, so at most `4`. -/
private theorem degree_le_four (G : SimpleGraph (Fin 3)) (v : Fin 3) : G.degree v ≤ 4 := by
  have := G.degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  omega

/-- The triangle is planar with maximum degree `2`, so it is well formed for `0 < K ≤ 3`. -/
private theorem triangle_wellFormed (K : ℕ) (h0 : 0 < K) (h3 : K ≤ 3) :
    WellFormed (triangle K) :=
  ⟨⟨by dsimp only; decide, by dsimp only; decide⟩, h0, h3,
    (triangle_graph K) ▸ top_isPlanar, degree_le_four _⟩

/-- The decision problem accepts the triangle with three colors. -/
example : chromaticNumberPlanarMaxDegreeFourDec (bitEncode (triangle 3)) = true := by
  have hf : GraphColoringFeasible (triangle 3) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    exact (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype.mono (by simp)
  simp [chromaticNumberPlanarMaxDegreeFourDec, bitDecode_bitEncode,
    triangle_wellFormed 3 (by decide) le_rfl, hf]

/-- It rejects the triangle with two colors: three pairwise adjacent vertices need three. -/
example : WellFormed (triangle 2) ∧
    chromaticNumberPlanarMaxDegreeFourDec (bitEncode (triangle 2)) = false := by
  have hf : ¬ GraphColoringFeasible (triangle 2) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    intro h
    exact h.cliqueFree (show 2 < 3 by decide) Finset.univ ⟨by simp, by simp⟩
  exact ⟨triangle_wellFormed 2 (by decide) (by decide), by
    simp [chromaticNumberPlanarMaxDegreeFourDec, bitDecode_bitEncode, hf]⟩

/-- Malformed: four colors for three vertices. The triangle is 4-colorable, so the feasibility
predicate alone accepts it; the bound `K ≤ |V|` rejects it. -/
example : GraphColoringFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) := by
  refine ⟨?_, fun h => absurd h.2.2.1 (by decide)⟩
  unfold GraphColoringFeasible
  rw [triangle_graph]
  exact (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype.mono (by simp)

/-- Malformed: the bound `0`, and a self-loop. -/
example : ¬ WellFormed (triangle 0) ∧ ¬ WellFormed ((1, [(0, 0)], 1) : GraphColoringInstance) :=
  ⟨fun h => absurd h.2.1 (by decide),
    fun h => absurd h.1 (by unfold GraphColoring.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticNumberPlanarMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberPlanarMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour
