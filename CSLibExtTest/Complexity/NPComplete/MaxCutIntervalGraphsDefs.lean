/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutIntervalGraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MaxCutInstance) :
    maxCutIntervalGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaxCutIntervalGraphsFeasible i := by
  simp [maxCutIntervalGraphsDec, bitDecode_bitEncode]

/-- The single edge `{0, 1}` is an interval graph: both vertices get the interval `[0, 0]`. -/
private theorem edge_isInterval :
    IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun u v huv => ?_⟩
  refine ⟨fun _ => ⟨0, by simp, by simp⟩, fun _ => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- Two isolated vertices form an interval graph: vertex `v` gets the point interval `[v, v]`. -/
private theorem empty_isInterval : IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 2 []) := by
  refine ⟨fun v => (v : ℕ), fun v => (v : ℕ), fun _ => le_rfl, fun u v huv => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.not_mem_nil,
    or_self, and_false, false_iff]
  rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have h : ((u : ℕ) : ℝ) = ((v : ℕ) : ℝ) := by linarith
  exact huv (Fin.ext (by exact_mod_cast h))

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` is not an interval graph: the intervals of the opposite
vertices `0` and `2` are disjoint, say with a gap after `I₀`; both `I₁` and `I₃` meet `I₀` and
`I₂`, so both contain the right end of `I₀`, and then `1` and `3` would be adjacent. -/
private theorem c4_not_isInterval :
    ¬ IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  rintro ⟨l, r, hlr, hadj⟩
  have adj : ∀ u v : Fin 4, u ≠ v →
      ((Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v ↔
        (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty) := hadj
  have e : ∀ u v : Fin 4, u ≠ v →
      ((Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v ↔
        (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
          ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)])) := fun u v huv => by
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, huv]
  have meet : ∀ u v : Fin 4, u ≠ v →
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
          ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) →
        ∃ x, l u ≤ x ∧ x ≤ r u ∧ l v ≤ x ∧ x ≤ r v := fun u v huv h => by
    obtain ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (adj u v huv).1 ((e u v huv).2 h)
    exact ⟨x, h1, h2, h3, h4⟩
  have apart : ∀ u v : Fin 4, u ≠ v →
      ¬ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
          ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) →
        ∀ x, l u ≤ x → x ≤ r u → l v ≤ x → x ≤ r v → False := fun u v huv h x h1 h2 h3 h4 =>
    h ((e u v huv).1 ((adj u v huv).2 ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩))
  obtain ⟨x01, a1, a2, a3, a4⟩ := meet 0 1 (by decide) (by decide)
  obtain ⟨x12, b1, b2, b3, b4⟩ := meet 1 2 (by decide) (by decide)
  obtain ⟨x23, c1, c2, c3, c4⟩ := meet 2 3 (by decide) (by decide)
  obtain ⟨x03, d1, d2, d3, d4⟩ := meet 0 3 (by decide) (by decide)
  have h02 := apart 0 2 (by decide) (by decide)
  have h13 := apart 1 3 (by decide) (by decide)
  rcases lt_or_ge (r 0) (l 2) with h | h
  · exact h13 (r 0) (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases lt_or_ge (r 2) (l 0) with h' | h'
    · exact h13 (r 2) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact h02 (max (l 0) (l 2)) (le_max_left _ _) (max_le (hlr 0) (by linarith))
        (le_max_right _ _) (max_le (by linarith) (hlr 2))

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (0, 3)]

/-- No cut of the triangle crosses all three edges: an odd cycle is not bipartite. -/
private theorem tri_not_cut : ¬ MaxCutFeasible ((3, tri, 3) : MaxCutInstance) := by
  rintro ⟨S, -, cut, hsub, hlen, hcross⟩
  have hc : cut = tri := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
  subst hc
  have h1 := hcross (0, 1) (by simp)
  have h2 := hcross (1, 2) (by simp)
  have h3 := hcross (0, 2) (by simp)
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;> simp_all

/-- The side `{0}` is crossed by the edge `(0, 1)`, so any graph with that edge has a cut of
size `1`. -/
private theorem cut_one (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 < n) (h : (0, 1) ∈ es) (K : ℕ)
    (hK : K ≤ 1) : MaxCutFeasible ((n, es, K) : MaxCutInstance) :=
  ⟨{0}, by simpa using by omega, [(0, 1)], List.singleton_sublist.mpr h, by simpa using hK,
    by decide⟩

/-- The triangle is an interval graph: every vertex gets the interval `[0, 0]`. -/
private theorem tri_isInterval : IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph 3 tri) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun u v huv => ?_⟩
  refine ⟨fun _ => ⟨0, by simp, by simp⟩, fun _ => ?_⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- The single edge with bound `1` is well formed and has a cut of size `1`: the decision problem
accepts it. -/
example : maxCutIntervalGraphsDec (bitEncode ((2, [(0, 1)], 1) : MaxCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) :=
    ⟨by unfold MaxCut.WellFormed; decide, edge_isInterval, by decide, by decide⟩
  have hf : MaxCutIntervalGraphsFeasible ((2, [(0, 1)], 1) : MaxCutInstance) :=
    cut_one 2 _ (by decide) (by simp) 1 le_rfl
  simp [maxCutIntervalGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The triangle with bound `3` is well formed (an interval graph), but no cut crosses all three
edges: the decision problem rejects it. -/
example : WellFormed ((3, tri, 3) : MaxCutInstance) ∧
    maxCutIntervalGraphsDec (bitEncode ((3, tri, 3) : MaxCutInstance)) = false :=
  ⟨⟨by unfold MaxCut.WellFormed; decide, tri_isInterval, by decide, by decide⟩, by
    simp [maxCutIntervalGraphsDec, bitDecode_bitEncode,
      show ¬ MaxCutIntervalGraphsFeasible ((3, tri, 3) : MaxCutInstance) from tri_not_cut]⟩

/-- The bound must be at least `1`: the bound `0` is feasible (the empty cut) but malformed. -/
example : MaxCutIntervalGraphsFeasible ((2, [(0, 1)], 0) : MaxCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : MaxCutInstance) :=
  ⟨cut_one 2 _ (by decide) (by simp) 0 (by decide), fun h => absurd h.2.2.1 (by decide)⟩

/-- The bound may not exceed the number of edges. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : MaxCutInstance) := fun h => absurd h.2.2.2 (by decide)

/-- The bound may equal the number of edges. -/
example : WellFormed ((2, [(0, 1)], 1) : MaxCutInstance) :=
  ⟨by unfold MaxCut.WellFormed; decide, edge_isInterval, by decide, by decide⟩

/-- The 4-cycle with bound `1` has a cut of size `1`, but it is not an interval graph: the decision
problem rejects it. -/
example : MaxCutIntervalGraphsFeasible ((4, c4, 1) : MaxCutInstance) ∧
    maxCutIntervalGraphsDec (bitEncode ((4, c4, 1) : MaxCutInstance)) = false := by
  have h : ¬ WellFormed ((4, c4, 1) : MaxCutInstance) := fun h => c4_not_isInterval h.2.1
  exact ⟨cut_one 4 _ (by decide) (by simp) 1 le_rfl,
    by simp [maxCutIntervalGraphsDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : maxCutIntervalGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutInstance) [true] = none := rfl
  simp [maxCutIntervalGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
