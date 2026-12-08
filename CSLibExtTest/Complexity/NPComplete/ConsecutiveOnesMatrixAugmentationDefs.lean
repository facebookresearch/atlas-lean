/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveOnesMatrixAugmentationInstance) :
    consecutiveOnesMatrixAugmentationDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsecutiveOnesMatrixAugmentationFeasible i := by
  simp [consecutiveOnesMatrixAugmentationDec, bitDecode_bitEncode]

/-- Every pair of three columns as a row, each twice, with flip budget `K`. -/
private abbrev pairs (K : ℕ) : ConsecutiveOnesMatrixAugmentationInstance :=
  (3, [[true, true, false], [true, true, false], [false, true, true], [false, true, true],
    [true, false, true], [true, false, true]], K)

/-- `entry` reads a short row's missing entries as `false`. -/
example : entry ((2, [[true]], 1) : ConsecutiveOnesMatrixAugmentationInstance) ⟨0, by decide⟩
    ⟨1, by decide⟩ = false := by
  decide

/-- The single row `101`. -/
private abbrev gapRow : ConsecutiveOnesMatrixAugmentationInstance := (3, [[true, false, true]], 1)

/-- The row `101` lacks consecutive ones in the given order but has them after a swap. -/
example : ¬ (∀ (r : Fin gapRow.2.1.length) (j₁ j₂ j₃ : Fin gapRow.1), j₁ ≤ j₂ → j₂ ≤ j₃ →
      entry gapRow r j₁ = true → entry gapRow r j₃ = true → entry gapRow r j₂ = true) ∧
    HasConsecutiveOnes (entry gapRow) :=
  ⟨by decide, ⟨Equiv.swap 1 2, by decide⟩⟩

/-- Filling the middle of both `101` rows gives a matrix with consecutive ones. -/
private theorem pairs2_feasible : ConsecutiveOnesMatrixAugmentationFeasible (pairs 2) :=
  ⟨fun r c => entry (pairs 2) r c || ((r : ℕ) ≥ 4 && (c : ℕ) = 1), by decide, by decide,
    ⟨Equiv.refl _, by decide⟩⟩

/-- The decision problem accepts the doubled pair matrix with budget `2`. -/
example : consecutiveOnesMatrixAugmentationDec (bitEncode (pairs 2)) = true := by
  have hw : WellFormed (pairs 2) := by unfold WellFormed; decide
  simp [consecutiveOnesMatrixAugmentationDec, bitDecode_bitEncode, hw, pairs2_feasible]

/-- In any column order, the pair at the two ends occurs in two rows, each with a gap. -/
private theorem pairs_gap : ∀ σ : Equiv.Perm (Fin (pairs 1).1),
    ∃ r₁ r₂ : Fin (pairs 1).2.1.length, r₁ ≠ r₂ ∧
      entry (pairs 1) r₁ (σ ⟨0, by decide⟩) = true ∧ entry (pairs 1) r₁ (σ ⟨2, by decide⟩) = true ∧
      entry (pairs 1) r₁ (σ ⟨1, by decide⟩) = false ∧
      entry (pairs 1) r₂ (σ ⟨0, by decide⟩) = true ∧ entry (pairs 1) r₂ (σ ⟨2, by decide⟩) = true ∧
      entry (pairs 1) r₂ (σ ⟨1, by decide⟩) = false := by
  decide

/-- Every column order needs two flips, so the budget `1` is not enough. -/
private theorem pairs1_infeasible : ¬ ConsecutiveOnesMatrixAugmentationFeasible (pairs 1) := by
  rintro ⟨B, hsup, hcard, σ, hc1p⟩
  obtain ⟨r₁, r₂, hne, a₁, c₁, b₁, a₂, c₂, b₂⟩ := pairs_gap σ
  have h₁ := hc1p r₁ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    (hsup _ _ a₁) (hsup _ _ c₁)
  have h₂ := hc1p r₂ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    (hsup _ _ a₂) (hsup _ _ c₂)
  have hsub : ({(r₁, σ ⟨1, by decide⟩), (r₂, σ ⟨1, by decide⟩)} :
      Finset (Fin (pairs 1).2.1.length × Fin (pairs 1).1)) ⊆
      Finset.univ.filter fun p => entry (pairs 1) p.1 p.2 = false ∧ B p.1 p.2 = true := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₁, h₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₂, h₂⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (by simp [hne])] at hle
  change _ ≤ 1 at hcard
  omega

/-- The decision problem rejects the doubled pair matrix with budget `1`. -/
example : WellFormed (pairs 1) ∧
    consecutiveOnesMatrixAugmentationDec (bitEncode (pairs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [consecutiveOnesMatrixAugmentationDec, bitDecode_bitEncode, pairs1_infeasible]

/-- A matrix that already has consecutive ones needs no flip, but the budget `0` is malformed.
-/
example : ConsecutiveOnesMatrixAugmentationFeasible ((1, [[true]], 0) :
      ConsecutiveOnesMatrixAugmentationInstance) ∧
    ¬ WellFormed ((1, [[true]], 0) : ConsecutiveOnesMatrixAugmentationInstance) :=
  ⟨⟨entry _, fun _ _ h => h, by decide, ⟨Equiv.refl _, by decide⟩⟩, by unfold WellFormed; decide⟩

/-- Malformed: a row of the wrong length. -/
example : ¬ WellFormed ((2, [[true]], 1) : ConsecutiveOnesMatrixAugmentationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : consecutiveOnesMatrixAugmentationDec [true] = false := by
  have h : bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) [true] = none := rfl
  simp [consecutiveOnesMatrixAugmentationDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
