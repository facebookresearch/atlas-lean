/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.RibosomePSiteOffset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ribosome profiling P-site offset tests

Fixtures: `reads₁`, thirteen reads of lengths `9`, `7` and `8` used with flanking length `2`, of
which exactly two are discarded (a read of length `9` with its 5' end at `-1` and one with its 3'
end at `0`); `reads₂`, three reads of length `11` used with flanking length `3`; `reads₃`, seven
reads of lengths `9` and `10` used with flanking length `2`; `reads₄`, `reads₂` with a read of
length `3` that flanking length `3` discards; `reads₅`, one read of length `4` that flanking length
`2` keeps, at both boundaries of the filter; and a profile `f₀` with values at an off-frame position
and at in-frame positions outside the window.

Checks:

* read ends, the flanking-length filter at both of its boundaries, the two windows, and values of
  the 5' and 3' profiles at discarded reads and at reads of another length;
* temporary offsets: `2` and `3` are both temporary 5' offsets and `3` and `4` both temporary 3'
  offsets of length `7`, whose profiles have plateaus, and `20` is neither for the read-free length
  `11`, its position lying outside both windows;
* read-level offsets, which leave out the discarded reads, the two modes `5` and `2` of the 5' ones
  and the mode `3` of the 3' ones for `reads₁`, the two modes `4` and `8` of `{4, 4, 8, 8}`, that
  `6` is no mode of the 5' read-level offsets of `reads₁` and `4` none of the empty multiset, and
  the optimal extremity and offset, including a tie that goes to the 5' end;
* profiles by distance, strict local maxima, neither plateau point of the 3' profile of length `7`
  being one, and corrected offsets on explicit sets, including two closest local maxima;
* four two-step estimates: on `reads₁` the 3' end is optimal with optimal offset `3`, and length
  `8` is corrected from `1` to `4`; on `reads₂` and `reads₃` the modes of the two multisets of
  read-level offsets occur equally often and the 5' end is optimal, and on `reads₃` length `10` is
  corrected from `2` to `5`; on `reads₄` the discarded read, whose 5' window is empty, takes no
  part; and seven choices of outputs that are no estimates, each failing one requirement: on
  `reads₁`, keeping the temporary 3' offset `1` of length `8`, the offset `7` of length `9`, which
  is no temporary 5' offset, the offset `4` of length `8`, which is no temporary 3' offset, and `6`,
  which is no mode of the 5' read-level offsets; on `reads₃`, `7`, which is no mode of the 3' ones;
  on `reads₅`, the offset `0`, which is no temporary 5' offset, and a corrected offset `0` that
  changes a temporary offset equal to the optimal offset `2`;
* P-sites, P-site profiles, the three sets of in-frame positions, and the TIS accuracy scores
  `2 / 3` of the P-site profile of `reads₁` for the corrected offsets at the 3' end, `8 / 11` of
  `f₀`, and `0` of the zero profile.
-/

@[expose] public section

namespace DomainsTest.Biology.Transcriptomics.RibosomePSiteOffset

open Domains.Biology.Transcriptomics.RibosomePSiteOffset

/-- Thirteen reads of lengths `9`, `7` and `8`; with flanking length `2`, the reads `⟨-1, 9⟩` and
`⟨-8, 9⟩` are discarded and the others kept. -/
def reads₁ : Multiset Read :=
  {⟨-5, 9⟩, ⟨-5, 9⟩, ⟨-5, 9⟩, ⟨-7, 9⟩, ⟨-1, 9⟩, ⟨-8, 9⟩,
    ⟨-3, 7⟩, ⟨-3, 7⟩, ⟨-2, 7⟩, ⟨-2, 7⟩,
    ⟨-6, 8⟩, ⟨-6, 8⟩, ⟨-3, 8⟩}

/-- Temporary 5' offsets of `reads₁` for flanking length `2`: `5`, `2` and `6` for the lengths `9`,
`7` and `8`. -/
def t5₁ : ℕ → ℤ
  | 9 => 5
  | 7 => 2
  | _ => 6

/-- Temporary 3' offsets of `reads₁` for flanking length `2`: `3`, `3` and `1` for the lengths `9`,
`7` and `8`. -/
def t3₁ : ℕ → ℤ
  | 8 => 1
  | _ => 3

/-- Corrected offsets of `reads₁` at the 3' end: `3` for the lengths `9` and `7` and `4` for the
length `8`. -/
def c₁ : ℕ → ℤ
  | 8 => 4
  | _ => 3

example : (⟨-5, 9⟩ : Read).threePrime = 3 := by decide
example : reads₁.filter (fun r => ¬ r.Retained 2) = {⟨-1, 9⟩, ⟨-8, 9⟩} := by decide
example : (⟨-2, 7⟩ : Read).Retained 2 := by decide
example : (⟨-7, 9⟩ : Read).Retained 2 := by decide
example : ¬ (⟨-1, 9⟩ : Read).Retained 2 := by decide
example : ¬ (⟨-8, 9⟩ : Read).Retained 2 := by decide
example : window5 9 2 = {-7, -6, -5, -4, -3, -2} := by decide
example : window3 9 2 = {1, 2, 3, 4, 5, 6} := by decide
example : profile5 2 reads₁ 9 (-5) = 3 := by decide
example : profile5 2 reads₁ 9 (-1) = 0 := by decide
example : profile5 2 reads₁ 9 (-8) = 0 := by decide
example : profile5 2 reads₁ 7 (-5) = 0 := by decide
example : profile5 2 reads₁ 8 (-6) = 2 := by decide
example : profile3 2 reads₁ 9 3 = 3 := by decide
example : profile3 2 reads₁ 9 7 = 0 := by decide
example : profile3 2 reads₁ 9 0 = 0 := by decide
example : profile3 2 reads₁ 7 3 = 2 := by decide
example : profile3 2 reads₁ 8 1 = 2 := by decide
example : profile3 2 reads₁ 7 1 = 0 := by decide
example : IsTemporaryOffset5 2 reads₁ 9 5 := by decide
example : ¬ IsTemporaryOffset5 2 reads₁ 9 7 := by decide
example : IsTemporaryOffset5 2 reads₁ 7 2 := by decide
example : IsTemporaryOffset5 2 reads₁ 7 3 := by decide
example : IsTemporaryOffset3 2 reads₁ 7 3 := by decide
example : IsTemporaryOffset3 2 reads₁ 7 4 := by decide
example : IsTemporaryOffset3 2 reads₁ 8 1 := by decide
example : ¬ IsTemporaryOffset3 2 reads₁ 8 4 := by decide
example : ¬ IsTemporaryOffset5 2 reads₁ 11 20 := by decide
example : ¬ IsTemporaryOffset3 2 reads₁ 11 20 := by decide
example : readOffsets 2 reads₁ t5₁ = {5, 5, 5, 5, 2, 2, 2, 2, 6, 6, 6} := by decide
example : readOffsets 2 reads₁ t3₁ = {3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1} := by decide

/-- `5` is a mode of the 5' read-level offsets of `reads₁`. -/
theorem isMode_t5₁ : IsMode (readOffsets 2 reads₁ t5₁) 5 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ readOffsets 2 reads₁ t5₁
  · revert y; decide
  · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _

/-- `3` is a mode of the 3' read-level offsets of `reads₁`. -/
theorem isMode_t3₁ : IsMode (readOffsets 2 reads₁ t3₁) 3 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ readOffsets 2 reads₁ t3₁
  · revert y; decide
  · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _

/-- `2` is also a mode of the 5' read-level offsets of `reads₁`: without the two discarded reads of
length `9`, both `5` and `2` occur four times. -/
theorem isMode_two_t5₁ : IsMode (readOffsets 2 reads₁ t5₁) 2 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ readOffsets 2 reads₁ t5₁
  · revert y; decide
  · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _

example : ¬ IsMode (readOffsets 2 reads₁ t5₁) 6 := fun h => absurd (h.2 5) (by decide)
example : ¬ IsMode (0 : Multiset ℤ) 4 := fun h => absurd h.1 (by decide)

/-- `4` is a mode of `{4, 4, 8, 8}`. -/
theorem isMode_four : IsMode ({4, 4, 8, 8} : Multiset ℤ) 4 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({4, 4, 8, 8} : Multiset ℤ)
  · revert y; decide
  · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _

/-- `8` is a mode of `{4, 4, 8, 8}`. -/
theorem isMode_eight : IsMode ({4, 4, 8, 8} : Multiset ℤ) 8 := by
  refine ⟨by decide, fun y => ?_⟩
  by_cases h : y ∈ ({4, 4, 8, 8} : Multiset ℤ)
  · revert y; decide
  · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
example : Extremity.fivePrime.pick (7 : ℤ) 9 = 7 := by decide
example : Extremity.threePrime.pick (7 : ℤ) 9 = 9 := by decide
example :
    optimalExtremity (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 = .threePrime := by
  decide
example : optimalExtremity {2, 2, 6} {9, 9, 4} 2 9 = .fivePrime := by decide
example : optimalExtremity {2, 2, 6} {9, 4} 2 9 = .fivePrime := by decide
example : optimalOffset (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 = 3 := by decide
example : optimalOffset {2, 2, 6} {9, 9, 4} 2 9 = 2 := by decide
example : optimalOffset {2, 2, 6} {9, 4} 2 9 = 2 := by decide
example : extremityProfile 2 reads₁ 8 .fivePrime 6 = 2 := by decide
example : extremityProfile 2 reads₁ 8 .threePrime 4 = 1 := by decide
example : ¬ IsStrictLocalMax (fun x : ℤ => x.toNat) 3 := by decide
example : ¬ IsStrictLocalMax (fun x : ℤ => (10 - x).toNat) 3 := by decide
example : (1 : ℤ) ∈ localMaxDistances 2 reads₁ 8 .threePrime := by decide
example : (4 : ℤ) ∈ localMaxDistances 2 reads₁ 8 .threePrime := by decide
example : (3 : ℤ) ∉ localMaxDistances 2 reads₁ 8 .threePrime := by decide
example : (6 : ℤ) ∈ localMaxDistances 2 reads₁ 8 .fivePrime := by decide
example : (3 : ℤ) ∉ localMaxDistances 2 reads₁ 7 .threePrime := by decide
example : (4 : ℤ) ∉ localMaxDistances 2 reads₁ 7 .threePrime := by decide

example : IsCorrectedOffset ↑({1, 4} : Finset ℤ) 3 1 4 := by
  norm_num [IsCorrectedOffset]
example : ¬ IsCorrectedOffset ↑({1, 4} : Finset ℤ) 3 1 1 := by
  norm_num [IsCorrectedOffset]
example : ¬ IsCorrectedOffset ↑({1, 4} : Finset ℤ) 3 1 3 := by
  norm_num [IsCorrectedOffset]
example : IsCorrectedOffset ↑({1, 4} : Finset ℤ) 3 3 3 := by
  norm_num [IsCorrectedOffset]
example : ¬ IsCorrectedOffset ↑({1, 4} : Finset ℤ) 3 3 4 := by
  norm_num [IsCorrectedOffset]
example : IsCorrectedOffset ↑({1, 5} : Finset ℤ) 3 1 1 := by
  norm_num [IsCorrectedOffset]
example : IsCorrectedOffset ↑({1, 5} : Finset ℤ) 3 1 5 := by
  norm_num [IsCorrectedOffset]

/-- A two-step estimate on `reads₁` for flanking length `2`. -/
theorem isTwoStepEstimate₁ : IsTwoStepEstimate 2 reads₁ t5₁ t3₁ 5 3 c₁ where
  temporary5 := by decide
  temporary3 := by decide
  mode5 := isMode_t5₁
  mode3 := isMode_t3₁
  corrected := by
    have hext : optimalExtremity (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 =
        .threePrime := by decide
    have ho : optimalOffset (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 = 3 := by
      decide
    rw [hext, ho]
    intro r hr hk
    have hl : r.length = 9 ∨ r.length = 7 ∨ r.length = 8 := by revert r; decide
    rcases hl with h | h | h <;> rw [h] <;> simp only [Extremity.pick]
    · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ⟨by decide, fun x hx => ?_⟩⟩
      have hx3 : x - 3 ≠ 0 := fun h0 => by
        rw [show x = 3 by omega] at hx
        exact absurd hx (by decide)
      have := Int.one_le_abs hx3
      simp only [c₁]
      norm_num
      exact this

example : ¬ IsTwoStepEstimate 2 reads₁ t5₁ t3₁ 5 3 t3₁ := fun h => by
  have h8 := h.corrected ⟨-3, 8⟩ (by decide) (by decide)
  have hext : optimalExtremity (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 =
      .threePrime := by decide
  have ho : optimalOffset (readOffsets 2 reads₁ t5₁) (readOffsets 2 reads₁ t3₁) 5 3 = 3 := by
    decide
  rw [hext, ho] at h8
  have := (h8.2 (by decide)).2 4 (by decide)
  norm_num [t3₁] at this

/-- Offsets `7`, `2` and `6` for the lengths `9`, `7` and `8`: `7` is no temporary 5' offset of
length `9`, though `-7` lies in its 5' window. -/
def t5₁' : ℕ → ℤ
  | 9 => 7
  | 7 => 2
  | _ => 6

/-- Offsets `3` for the lengths `9` and `7` and `4` for the length `8`: `4` is no temporary 3'
offset of length `8`, though it lies in its 3' window. -/
def t3₁' : ℕ → ℤ
  | 8 => 4
  | _ => 3

example : ¬ IsTwoStepEstimate 2 reads₁ t5₁' t3₁ 7 3 c₁ := fun h =>
  absurd (h.temporary5 ⟨-5, 9⟩ (by decide) (by decide)) (by decide)
example : ¬ IsTwoStepEstimate 2 reads₁ t5₁ t3₁' 5 3 c₁ := fun h =>
  absurd (h.temporary3 ⟨-6, 8⟩ (by decide) (by decide)) (by decide)
example : ¬ IsTwoStepEstimate 2 reads₁ t5₁ t3₁ 6 3 c₁ := fun h => absurd (h.mode5.2 5) (by decide)

/-- Three reads of length `11`. -/
def reads₂ : Multiset Read := {⟨-4, 11⟩, ⟨-4, 11⟩, ⟨-7, 11⟩}

/-- A two-step estimate on `reads₂` for flanking length `3`. -/
theorem isTwoStepEstimate₂ :
    IsTwoStepEstimate 3 reads₂ (fun _ => 4) (fun _ => 6) 4 6 (fun _ => 4) where
  temporary5 := by decide
  temporary3 := by decide
  mode5 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 3 reads₂ (fun _ => 4)
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  mode3 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 3 reads₂ (fun _ => 6)
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  corrected := by
    have hext : optimalExtremity (readOffsets 3 reads₂ (fun _ => 4))
        (readOffsets 3 reads₂ (fun _ => 6)) 4 6 = .fivePrime := by decide
    have ho : optimalOffset (readOffsets 3 reads₂ (fun _ => 4)) (readOffsets 3 reads₂ (fun _ => 6))
        4 6 = 4 := by decide
    rw [hext, ho]
    intro r _ _
    exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- Seven reads of lengths `9` and `10`. -/
def reads₃ : Multiset Read := {⟨-4, 9⟩, ⟨-4, 9⟩, ⟨-4, 9⟩, ⟨-4, 9⟩, ⟨-2, 10⟩, ⟨-2, 10⟩, ⟨-5, 10⟩}

/-- Temporary 5' offsets of `reads₃` for flanking length `2`: `4` for the length `9` and `2` for the
length `10`. -/
def t5₃ : ℕ → ℤ
  | 10 => 2
  | _ => 4

/-- Temporary 3' offsets of `reads₃` for flanking length `2`: `4` for the length `9` and `7` for the
length `10`. -/
def t3₃ : ℕ → ℤ
  | 10 => 7
  | _ => 4

/-- Corrected offsets of `reads₃` at the 5' end: `4` for the length `9` and `5` for the length `10`.
-/
def c₃ : ℕ → ℤ
  | 10 => 5
  | _ => 4

/-- A two-step estimate on `reads₃` for flanking length `2`. -/
theorem isTwoStepEstimate₃ : IsTwoStepEstimate 2 reads₃ t5₃ t3₃ 4 4 c₃ where
  temporary5 := by decide
  temporary3 := by decide
  mode5 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 2 reads₃ t5₃
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  mode3 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 2 reads₃ t3₃
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  corrected := by
    have hext : optimalExtremity (readOffsets 2 reads₃ t5₃) (readOffsets 2 reads₃ t3₃) 4 4 =
        .fivePrime := by decide
    have ho : optimalOffset (readOffsets 2 reads₃ t5₃) (readOffsets 2 reads₃ t3₃) 4 4 = 4 := by
      decide
    rw [hext, ho]
    intro r hr hk
    have hl : r.length = 9 ∨ r.length = 10 := by revert r; decide
    rcases hl with h | h <;> rw [h] <;> simp only [Extremity.pick]
    · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ⟨by decide, fun x hx => ?_⟩⟩
      have hx4 : x - 4 ≠ 0 := fun h0 => by
        rw [show x = 4 by omega] at hx
        exact absurd hx (by decide)
      have := Int.one_le_abs hx4
      simp only [c₃]
      norm_num
      exact this

example : (2 : ℤ) ∈ localMaxDistances 2 reads₃ 10 .fivePrime := by decide
example : (5 : ℤ) ∈ localMaxDistances 2 reads₃ 10 .fivePrime := by decide
example : (4 : ℤ) ∈ localMaxDistances 2 reads₃ 10 .threePrime := by decide
example : (7 : ℤ) ∈ localMaxDistances 3 reads₂ 11 .fivePrime := by decide
example :
    (readOffsets 3 reads₂ (fun _ => 4)).count 4 = (readOffsets 3 reads₂ (fun _ => 6)).count 6 := by
  decide
example : (readOffsets 2 reads₃ t5₃).count 4 = (readOffsets 2 reads₃ t3₃).count 4 := by decide
example : (6 : ℤ) ∉ localMaxDistances 3 reads₂ 11 .fivePrime := by decide

example : ¬ IsTwoStepEstimate 2 reads₃ t5₃ t3₃ 4 7 c₃ := fun h => absurd (h.mode3.2 4) (by decide)

/-- `reads₂` with the read `⟨0, 3⟩`, which flanking length `3` discards. -/
def reads₄ : Multiset Read := ⟨0, 3⟩ ::ₘ reads₂

/-- Offsets `4` for the length `11` and `0` for any other length. -/
def t5₄ : ℕ → ℤ
  | 11 => 4
  | _ => 0

/-- Offsets `6` for the length `11` and `0` for any other length. -/
def t3₄ : ℕ → ℤ
  | 11 => 6
  | _ => 0

example : ¬ (⟨0, 3⟩ : Read).Retained 3 := by decide
example : window5 3 3 = ∅ := by decide
example : ¬ IsTemporaryOffset5 3 reads₄ 3 0 := by decide
example : readOffsets 3 reads₄ t5₄ = {4, 4, 4} := by decide

/-- A two-step estimate on `reads₄` for flanking length `3`: the discarded read of length `3` takes
no part, and the offsets `0` given to its length are no temporary offsets. -/
theorem isTwoStepEstimate₄ : IsTwoStepEstimate 3 reads₄ t5₄ t3₄ 4 6 (fun _ => 4) where
  temporary5 := by decide
  temporary3 := by decide
  mode5 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 3 reads₄ t5₄
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  mode3 := by
    refine ⟨by decide, fun y => ?_⟩
    by_cases h : y ∈ readOffsets 3 reads₄ t3₄
    · revert y; decide
    · rw [Multiset.count_eq_zero.2 h]; exact Nat.zero_le _
  corrected := by
    have hext : optimalExtremity (readOffsets 3 reads₄ t5₄) (readOffsets 3 reads₄ t3₄) 4 6 =
        .fivePrime := by decide
    have ho : optimalOffset (readOffsets 3 reads₄ t5₄) (readOffsets 3 reads₄ t3₄) 4 6 = 4 := by
      decide
    rw [hext, ho]
    intro r hr hk
    have hl : r.length = 11 := by revert r; decide
    rw [hl]
    exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- One read of length `4` with its 5' end at `-2` and its 3' end at `1`: flanking length `2` keeps
it, both of its ends lying on the boundaries of the filter. -/
def reads₅ : Multiset Read := {⟨-2, 4⟩}

example : window5 4 2 = {-2} := by decide
example : window3 4 2 = {1} := by decide
example : ¬ IsTwoStepEstimate 2 reads₅ (fun _ => 0) (fun _ => 1) 0 1 (fun _ => 0) := fun h =>
  absurd (h.temporary5 ⟨-2, 4⟩ (by decide) (by decide)) (by decide)
example : ¬ IsTwoStepEstimate 2 reads₅ (fun _ => 2) (fun _ => 1) 2 1 (fun _ => 0) := fun h =>
  absurd ((h.corrected ⟨-2, 4⟩ (by decide) (by decide)).1 (by decide)) (by decide)

example : pSite .fivePrime (fun L => (L : ℤ) - 3) ⟨-7, 9⟩ = -1 := by decide
example : pSite .threePrime (fun L => (L : ℤ) - 3) ⟨-7, 9⟩ = -5 := by decide
example : pSiteProfile .threePrime c₁ reads₁ 0 = 6 := by decide
example : pSiteProfile .threePrime c₁ reads₁ (-3) = 3 := by decide
example : upstreamFrame = {-15, -12, -9, -6, -3} := by decide
example : downstreamFrame = {0, 3, 6, 9, 12} := by decide
example : tisWindowFrame = {-15, -12, -9, -6, -3, 0, 3, 6, 9, 12} := by decide

example : tisAccuracyScore (fun x => (pSiteProfile .threePrime c₁ reads₁ x : ℚ)) = 2 / 3 := by
  rw [tisAccuracyScore, ← Nat.cast_sum, ← Nat.cast_sum,
    show ∑ x ∈ downstreamFrame, pSiteProfile .threePrime c₁ reads₁ x = 6 by decide,
    show ∑ x ∈ tisWindowFrame, pSiteProfile .threePrime c₁ reads₁ x = 9 by decide]
  norm_num

/-- A profile with values at upstream and downstream in-frame positions, at the off-frame position
`1`, and at the in-frame positions `-18` and `15` outside the window. -/
def f₀ (x : ℤ) : ℚ :=
  if x = -12 then 1 else if x = -3 then 2 else if x = 0 then 5 else if x = 6 then 3
  else if x = 1 then 11 else if x = 15 then 13 else if x = -18 then 17 else 0

example : tisAccuracyScore f₀ = 8 / 11 := by
  simp only [tisAccuracyScore, show downstreamFrame = {0, 3, 6, 9, 12} by decide,
    show tisWindowFrame = {-15, -12, -9, -6, -3, 0, 3, 6, 9, 12} by decide]
  norm_num [f₀, Finset.sum_insert]

example : tisAccuracyScore (fun _ : ℤ => (0 : ℚ)) = 0 := by
  simp [tisAccuracyScore]

end DomainsTest.Biology.Transcriptomics.RibosomePSiteOffset
