/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutThicknessDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : SimpleMaxCutThicknessInstance) :
    simpleMaxCutThicknessDec k (bitEncode i) = true ↔
      WellFormed k i ∧ SimpleMaxCutThicknessFeasible i := by
  simp [simpleMaxCutThicknessDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : MaxCutInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The side `{0}` cuts the two edges at `0`. -/
private theorem tri_two : MaxCutFeasible (tri 2) :=
  ⟨{0}, by decide, [(0, 1), (0, 2)], by decide, by decide, by decide⟩

/-- No cut of the triangle has size `3`: an odd cycle cannot have every edge cross. -/
private theorem tri_not_three : ¬ MaxCutFeasible (tri 3) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  obtain rfl : cut = [(0, 1), (1, 2), (0, 2)] := hsub.eq_of_length_le (by simpa using hlen)
  have a := hcross (0, 1) (by simp)
  have b := hcross (1, 2) (by simp)
  have c := hcross (0, 2) (by simp)
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> simp_all

open GraphThickness (GraphThicknessFeasible edgeClass)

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

/-- With one layer every edge is in it, so the triangle has thickness `1`. -/
private theorem tri_thickness : GraphThicknessFeasible
    ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphThickness.GraphThicknessInstance) := by
  refine ⟨fun _ => ⟨0, by decide⟩, fun c => ?_⟩
  have hc : edgeClass ((3, [(0, 1), (1, 2), (0, 2)], 1) : GraphThickness.GraphThicknessInstance)
      (fun _ => ⟨0, by decide⟩) c = [(0, 1), (1, 2), (0, 2)] := by
    fin_cases c; decide
  have htop : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  rw [hc]
  exact htop ▸ top_isPlanar

/-- The question is exactly MAXIMUM CUT's. -/
example (i : SimpleMaxCutThicknessInstance) :
    SimpleMaxCutThicknessFeasible i ↔ MaxCutFeasible i := Iff.rfl

/-- The thickness instance keeps the vertices and edges and takes `k` as its bound. -/
example : withThickness 2 (tri 5) = (3, [(0, 1), (1, 2), (0, 2)], 2) := rfl

/-- The triangle has thickness `1` and a cut of size `2`: accepted for `k = 1`. -/
example : simpleMaxCutThicknessDec 1 (bitEncode (tri 2)) = true := by
  have hw : WellFormed 1 (tri 2) := ⟨by unfold MaxCut.WellFormed; decide, tri_thickness,
      by decide⟩
  simp [simpleMaxCutThicknessDec, bitDecode_bitEncode, hw, SimpleMaxCutThicknessFeasible, tri_two]

/-- The triangle is a well-formed thickness-`1` instance with no cut of size `3`: rejected. -/
example : WellFormed 1 (tri 3) ∧ simpleMaxCutThicknessDec 1 (bitEncode (tri 3)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, tri_thickness, by decide⟩,
    by simp [simpleMaxCutThicknessDec, bitDecode_bitEncode, SimpleMaxCutThicknessFeasible,
      tri_not_three]⟩

/-- With no layers the triangle's edges have nowhere to go: malformed for `k = 0`, although the
triangle has a cut of size `2`. -/
example : MaxCutFeasible (tri 2) ∧ simpleMaxCutThicknessDec 0 (bitEncode (tri 2)) = false := by
  have hw : ¬ WellFormed 0 (tri 2) := fun h => by
    obtain ⟨f, -⟩ := h.2.1
    exact (f ⟨0, by decide⟩).elim0
  exact ⟨tri_two, by simp [simpleMaxCutThicknessDec, bitDecode_bitEncode, hw]⟩

/-- The empty side and the empty cut meet the bound `0`, but `K = 0` is malformed. -/
example : MaxCutFeasible ((1, [], 0) : MaxCutInstance) ∧
    ¬ WellFormed 1 ((1, [], 0) : MaxCutInstance) :=
  ⟨⟨∅, by decide, [], by decide, by decide, by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- A reversed copy of an edge is malformed, although the side `{0}` cuts both copies. -/
example : MaxCutFeasible ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) ∧
    ¬ WellFormed 1 ((2, [(0, 1), (1, 0)], 2) : MaxCutInstance) :=
  ⟨⟨{0}, by decide, [(0, 1), (1, 0)], by decide, by decide, by decide⟩,
    fun h => absurd h.1 (by unfold MaxCut.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : simpleMaxCutThicknessDec k [true] = false := by
  have h : bitDecode (α := SimpleMaxCutThicknessInstance) [true] = none := rfl
  simp [simpleMaxCutThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness
