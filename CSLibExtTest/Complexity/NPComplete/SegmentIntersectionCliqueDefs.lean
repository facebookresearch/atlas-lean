/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SegmentIntersectionCliqueDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open RayIntersectionClique (toInt)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SegmentIntersectionCliqueInstance) :
    segmentIntersectionCliqueDec (bitEncode i) = true ↔
      WellFormed i ∧ SegmentIntersectionCliqueFeasible i := by
  simp [segmentIntersectionCliqueDec, bitDecode_bitEncode]

/-- A pair of segments whose point sets meet spans a clique of size `2`. -/
private theorem feasible_pair (σ τ : Seg) (K : ℕ) (hK : K ≤ 2)
    (h : (segPoints σ ∩ segPoints τ).Nonempty) :
    SegmentIntersectionCliqueFeasible ([σ, τ], K) := by
  refine ⟨Finset.univ, by simpa using hK, ?_⟩
  intro x _ y _ hxy
  rw [Graph, SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd rfl hxy

/-- A pair of disjoint segments has no clique of size `2`. -/
private theorem not_feasible_pair (σ τ : Seg) (h : segPoints σ ∩ segPoints τ = ∅) :
    ¬ SegmentIntersectionCliqueFeasible ([σ, τ], 2) := by
  rintro ⟨S, hS, hc⟩
  have hu : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS))
  have hadj := hc (by simp [hu] : (0 : Fin 2) ∈ (S : Set (Fin 2)))
    (by simp [hu] : (1 : Fin 2) ∈ (S : Set (Fin 2))) (by simp)
  rw [Graph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with h' | h'
  · exact h'.ne_empty h
  · exact h'.ne_empty (by rw [Set.inter_comm]; exact h)

/-- The segment from `(0, 0)` to `(2, 2)`. -/
private abbrev diag : Seg := (((0, 0), (0, 0)), ((2, 0), (2, 0)))

/-- The segment from `(0, 2)` to `(2, 0)`. -/
private abbrev anti : Seg := (((0, 0), (2, 0)), ((2, 0), (0, 0)))

/-- The segment from `(0, 0)` to `(1, 0)`. -/
private abbrev low : Seg := (((0, 0), (0, 0)), ((1, 0), (0, 0)))

/-- The segment from `(0, 1)` to `(1, 1)`. -/
private abbrev high : Seg := (((0, 0), (1, 0)), ((1, 0), (1, 0)))

/-- Encoded integers read as differences, and points take both coordinates. -/
example : toPoint ((3, 5), (2, 0)) = (-2, 2) := by norm_num [toPoint, toInt]

/-- The two diagonals of the square `[0, 2]²` cross at `(1, 1)`, and only the first contains
`(0, 0)`: a clique of size `2`, accepted with `K = 2`. -/
example : segmentIntersectionCliqueDec
    (bitEncode (([diag, anti], 2) : SegmentIntersectionCliqueInstance)) = true := by
  have hm : (segPoints diag ∩ segPoints anti).Nonempty :=
    ⟨(1, 1), ⟨1 / 2, by norm_num, by norm_num, by norm_num [toPoint, toInt],
      by norm_num [toPoint, toInt]⟩, ⟨1 / 2, by norm_num, by norm_num,
      by norm_num [toPoint, toInt], by norm_num [toPoint, toInt]⟩⟩
  have hne : segPoints diag ≠ segPoints anti := by
    intro e
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ segPoints anti :=
      e ▸ ⟨0, le_rfl, by norm_num, by norm_num [toPoint, toInt], by norm_num [toPoint, toInt]⟩
    obtain ⟨t, -, -, hx, hy⟩ := h0
    norm_num [toPoint, toInt] at hx hy
    linarith
  have hw : WellFormed (([diag, anti], 2) : SegmentIntersectionCliqueInstance) :=
    ⟨by intro σ hσ; simp at hσ; rcases hσ with rfl | rfl <;> norm_num [toPoint, toInt],
      by simpa using hne, by decide, by decide⟩
  simp [segmentIntersectionCliqueDec, bitDecode_bitEncode, hw, feasible_pair _ _ 2 le_rfl hm]

/-- Two parallel horizontal segments never meet: the well-formed instance is rejected with
`K = 2`. -/
example : WellFormed (([low, high], 2) : SegmentIntersectionCliqueInstance) ∧
    segmentIntersectionCliqueDec
      (bitEncode (([low, high], 2) : SegmentIntersectionCliqueInstance)) = false := by
  have h : segPoints low ∩ segPoints high = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, -, -, -, hy⟩ ⟨s, -, -, -, hy'⟩
    norm_num [toPoint, toInt] at hy hy'
    linarith
  have hne : segPoints low ≠ segPoints high := fun e => by
    have hm : ((0 : ℝ), (0 : ℝ)) ∈ segPoints low :=
      ⟨0, le_rfl, by norm_num, by norm_num [toPoint, toInt], by norm_num [toPoint, toInt]⟩
    exact (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨hm, e ▸ hm⟩
  exact ⟨⟨by intro σ hσ; simp at hσ; rcases hσ with rfl | rfl <;> norm_num [toPoint, toInt],
      by simpa using hne, by decide, by decide⟩,
    by simp [segmentIntersectionCliqueDec, bitDecode_bitEncode, not_feasible_pair _ _ h]⟩

/-- A segment with equal endpoints `(0, 0)` is a single point, which the segment from `(-1, 0)`
to `(1, 0)` passes: a clique of size `2`, but equal endpoints are malformed. -/
example : SegmentIntersectionCliqueFeasible
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        SegmentIntersectionCliqueInstance) ∧
    segmentIntersectionCliqueDec (bitEncode
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        SegmentIntersectionCliqueInstance)) = false := by
  have hw : ¬ WellFormed
      (([(((0, 0), (0, 0)), ((0, 0), (0, 0))), (((0, 1), (0, 0)), ((1, 0), (0, 0)))], 2) :
        SegmentIntersectionCliqueInstance) := fun h =>
    h.1 _ (List.mem_cons_self ..) rfl
  exact ⟨feasible_pair _ _ 2 le_rfl
      ⟨(0, 0), ⟨0, le_rfl, by norm_num, by norm_num [toPoint, toInt],
        by norm_num [toPoint, toInt]⟩,
        ⟨1 / 2, by norm_num, by norm_num, by norm_num [toPoint, toInt],
          by norm_num [toPoint, toInt]⟩⟩,
    by simp [segmentIntersectionCliqueDec, bitDecode_bitEncode, hw]⟩

/-- A segment and its reversal are one point set: listing both is malformed, although they meet
and form a clique of size `2`. -/
example : SegmentIntersectionCliqueFeasible
      (([low, (((1, 0), (0, 0)), ((0, 0), (0, 0)))], 2) : SegmentIntersectionCliqueInstance) ∧
    segmentIntersectionCliqueDec (bitEncode
      (([low, (((1, 0), (0, 0)), ((0, 0), (0, 0)))], 2) : SegmentIntersectionCliqueInstance)) =
      false := by
  have heq : segPoints low = segPoints (((1, 0), (0, 0)), ((0, 0), (0, 0))) := by
    ext p
    constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
      exact ⟨1 - t, by linarith, by linarith, by norm_num [toPoint, toInt] at hx ⊢; linarith,
        by norm_num [toPoint, toInt] at hy ⊢; linarith⟩
  have hw : ¬ WellFormed (([low, (((1, 0), (0, 0)), ((0, 0), (0, 0)))], 2) :
      SegmentIntersectionCliqueInstance) := fun h => by
    have := h.2.1
    simp [heq] at this
  exact ⟨feasible_pair _ _ 2 le_rfl
      ⟨(0, 0), ⟨0, le_rfl, by norm_num, by norm_num [toPoint, toInt],
        by norm_num [toPoint, toInt]⟩, heq ▸ ⟨0, le_rfl, by norm_num,
          by norm_num [toPoint, toInt], by norm_num [toPoint, toInt]⟩⟩,
    by simp [segmentIntersectionCliqueDec, bitDecode_bitEncode, hw]⟩

/-- The bound must satisfy `0 < K` and `K ≤` the number of segments. -/
example : ¬ WellFormed (([diag, anti], 0) : SegmentIntersectionCliqueInstance) ∧
    ¬ WellFormed (([diag, anti], 3) : SegmentIntersectionCliqueInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : segmentIntersectionCliqueDec [true] = false := by
  have h : bitDecode (α := SegmentIntersectionCliqueInstance) [true] = none := rfl
  simp [segmentIntersectionCliqueDec, h]

end MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique
