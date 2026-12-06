/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AchromaticNumberInstance) :
    achromaticNumberIntervalGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ AchromaticNumberFeasible i := by
  simp [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode]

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

/-- The decision problem accepts the single edge with the bound `2`. -/
example : achromaticNumberIntervalGraphsDec
    (bitEncode ((2, [(0, 1)], 2) : AchromaticNumberInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, edge_isInterval, by decide⟩
  have hf : AchromaticNumberFeasible (2, [(0, 1)], 2) := ⟨2, le_rfl, [0, 1], by decide⟩
  simp [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices form a well-formed interval-graph instance with achromatic number `1`:
the bound `2` is rejected. -/
example : achromaticNumberIntervalGraphsDec
    (bitEncode ((2, [], 2) : AchromaticNumberInstance)) = false := by
  have hw : WellFormed ((2, [], 2) : AchromaticNumberInstance) :=
    ⟨by unfold AchromaticNumber.WellFormed; decide, empty_isInterval, by decide⟩
  have hf : ¬ AchromaticNumberFeasible (2, [], 2) := by
    rintro ⟨q, hq, c, -, -, -, -, hpair⟩
    dsimp only at hq
    obtain ⟨e, he, -⟩ := hpair 0 (by omega) 1 (by omega) (by decide)
    simp at he
  simp [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The 4-cycle is feasible for the bound `1` (colors alternate `0, 1`), but it is not an
interval graph: the interval clause rejects it. -/
example : AchromaticNumberFeasible (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1) ∧
    achromaticNumberIntervalGraphsDec
      (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1) : AchromaticNumberInstance)) =
        false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1) : AchromaticNumberInstance) :=
    fun h => c4_not_isInterval h.2.1
  exact ⟨⟨2, by decide, [0, 1, 0, 1], by decide⟩,
    by simp [achromaticNumberIntervalGraphsDec, bitDecode_bitEncode, hw]⟩

/-- The bound `0` is feasible, but the instance must have `0 < K`. -/
example : AchromaticNumberFeasible (2, [(0, 1)], 0) ∧
    ¬ WellFormed ((2, [(0, 1)], 0) : AchromaticNumberInstance) :=
  ⟨⟨2, by decide, [0, 1], by decide⟩, fun h => absurd h.2.2 (by decide)⟩

/-- An endpoint outside the vertex set is malformed for the underlying instance. -/
example : ¬ WellFormed ((2, [(0, 2)], 1) : AchromaticNumberInstance) := fun h =>
  absurd h.1 (by unfold AchromaticNumber.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : achromaticNumberIntervalGraphsDec [true] = false := by
  have h : bitDecode (α := AchromaticNumberInstance) [true] = none := rfl
  simp [achromaticNumberIntervalGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
