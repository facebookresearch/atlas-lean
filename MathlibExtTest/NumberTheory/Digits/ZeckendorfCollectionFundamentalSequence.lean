/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBasisDigits

/-! # Tests for fundamental sequences of Zeckendorf collections -/

namespace MetaMathlibExtTest.ZeckendorfCollectionFundamentalSequence

open MetaMathlibExt Finsupp

private noncomputable abbrev basisCollection : Set (ℕ →₀ ℕ) :=
  insert 0 (Set.range fun i : ℕ => single i 1)

private abbrev weights (n : ℕ) := n + 1

private theorem eval_zero (H : ℕ → ℕ) : zeckendorfEval H 0 = 0 := by
  simpa using zeckendorfEval_single H 0 0

private theorem eval_basis (H : ℕ → ℕ) (i : ℕ) : zeckendorfEval H (single i 1) = H i := by
  simpa using zeckendorfEval_single H i 1

private theorem weights_mono : StrictMono weights := fun _ _ h => Nat.succ_lt_succ h

-- Zero represents zero, and the digit at index i is the only representation of i + 1.
private theorem weights_bij : Set.BijOn (zeckendorfEval weights) basisCollection Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · rintro _ (rfl | ⟨i, rfl⟩) _ (rfl | ⟨j, rfl⟩) h
    · rfl
    · simp [eval_zero, eval_basis] at h
    · simp [eval_zero, eval_basis] at h
    · simp only [eval_basis, weights] at h
      rw [Nat.succ.inj h]
  · intro n _
    cases n with
    | zero => exact ⟨0, Set.mem_insert _ _, eval_zero _⟩
    | succ i => exact ⟨single i 1, Set.mem_insert_of_mem _ (Set.mem_range_self i), eval_basis _ i⟩

-- An independent uniqueness check: strict increase forces H i ≥ i + 1, and surjectivity
-- cannot skip i + 1. The earlier indices already represent exactly 1 through i.
example : ∃! H : ℕ → ℕ, StrictMono H ∧ (∀ i, 0 < H i) ∧
    Set.BijOn (zeckendorfEval H) basisCollection Set.univ := by
  refine ⟨weights, ⟨weights_mono, Nat.succ_pos, weights_bij⟩, ?_⟩
  rintro H ⟨hmono, hpos, hbij⟩
  have hlower (i : ℕ) : i + 1 ≤ H i := by
    induction i with
    | zero => exact hpos 0
    | succ i ih => exact ih.trans_lt (hmono i.lt_succ_self)
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨z, hz, he⟩ := hbij.surjOn (Set.mem_univ (i + 1))
    rcases hz with rfl | ⟨j, rfl⟩
    · simp [eval_zero] at he
    · rw [eval_basis] at he
      have hj := hlower j
      have hji : j = i := by
        by_contra hne
        have hlt : j < i := by omega
        have h := ih j hlt
        dsimp [weights] at h
        omega
      simpa [hji] using he

-- The predecessor of the digit at index 2 has value 2, so the next weight is 1 + 2 = 3.
example : zeckendorfEval weights (single 1 1) = 2 ∧
    weights 2 = weights 0 + zeckendorfEval weights (single 1 1) := by
  simp [eval_basis, weights]

-- Order preservation and reflection across a carry, in both directions.
example :
    (AscLexLT (single 0 1) (single 1 1) ↔
      zeckendorfEval weights (single 0 1) < zeckendorfEval weights (single 1 1)) ∧
    (AscLexLT (single 1 1) (single 0 1) ↔
      zeckendorfEval weights (single 1 1) < zeckendorfEval weights (single 0 1)) := by
  simp only [ascLexLT_single_one_iff, eval_basis, weights, Nat.add_lt_add_iff_right, and_self]

-- A client uses the theorem on the same collection to identify any fundamental sequence.
example (H : ℕ → ℕ) (hmono : StrictMono H) (hpos : ∀ i, 0 < H i)
    (hbij : Set.BijOn (zeckendorfEval H) basisCollection Set.univ) : H = weights := by
  obtain ⟨hE, hpred⟩ := isZeckendorfCollection_zero_insert_range_single_one
  have hθ (m : ℕ) (hm : 1 ≤ m) :
      IsImmediatePredecessor basisCollection (single m 1) (single (m - 1) 1) := by
    simpa [Nat.sub_add_cancel hm] using hpred (m - 1)
  exact (existsUnique_zeckendorf_fundamentalSequence hE _ hθ).1.unique
    ⟨hmono, hpos, hbij⟩ ⟨weights_mono, Nat.succ_pos, weights_bij⟩

-- A client applies the recurrence at the first carry and compares the two basis digits.
example : 2 = (1 : ℕ) + 1 ∧
    (AscLexLT (single 0 1) (single 1 1) ↔
      zeckendorfEval weights (single 0 1) < zeckendorfEval weights (single 1 1)) := by
  obtain ⟨hE, hpred⟩ := isZeckendorfCollection_zero_insert_range_single_one
  have hθ (m : ℕ) (hm : 1 ≤ m) :
      IsImmediatePredecessor basisCollection (single m 1) (single (m - 1) 1) := by
    simpa [Nat.sub_add_cancel hm] using hpred (m - 1)
  obtain ⟨hrec, horder⟩ := (existsUnique_zeckendorf_fundamentalSequence hE _ hθ).2
    weights weights_mono Nat.succ_pos weights_bij
  have hmem (i : ℕ) : single i 1 ∈ basisCollection :=
    Set.mem_insert_of_mem _ (Set.mem_range_self i)
  refine ⟨?_, horder _ (hmem 0) _ (hmem 1)⟩
  exact (hrec 1 le_rfl).trans (congrArg (weights 0 + ·) (eval_basis weights 0))

end MetaMathlibExtTest.ZeckendorfCollectionFundamentalSequence
