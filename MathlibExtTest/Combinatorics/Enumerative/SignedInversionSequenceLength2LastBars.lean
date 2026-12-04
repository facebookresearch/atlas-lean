/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars

/-! # Tests for signed inversion sequence Wilf-equivalences proved by retaining last bars -/

namespace MetaMathlibExt.signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.Tests

private abbrev BoundedWord := (i : Fin 3) → Fin (i.val + 1) × Bool

private def word (a : BoundedWord) (i : Fin 3) : ℕ × Bool :=
  ((a i).1.val, (a i).2)

private def avoids (B : Finset SignedPattern2) (a : BoundedWord) : Prop :=
  ∀ p ∈ B, ¬ SignedInvSeqContains (word a) p

private instance decidableAvoids (B : Finset SignedPattern2) : DecidablePred (avoids B) :=
  fun a => decidable_of_iff
    (∀ p ∈ B, ¬ ∃ i j : Fin 3, i < j ∧ compare (word a i).1 (word a j).1 = p.ord ∧
      (word a i).2 = p.bar₁ ∧ (word a j).2 = p.bar₂)
    (by simp only [avoids, signedInvSeqContains_iff])

private theorem count_eq_fintype_card (B : Finset SignedPattern2) :
    signedInvAvoidCount B 3 = Fintype.card {a // avoids B a} := by
  let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ B, ¬ SignedInvSeqContains e p} ≃ {a // avoids B a} := {
    toFun := fun ⟨e, bound, h⟩ =>
      ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), h⟩
    invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [signedInvAvoidCount_eq_card, Nat.card_congr equiv, Nat.card_eq_fintype_card]

-- Enumerate the length-three avoiders on the left of each equivalence.
-- The two different counts distinguish the two pairs of pattern sets.
example :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩,
      ⟨.gt, false, true⟩} 3 = 23 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.1 3, count_eq_fintype_card]
  decide

example :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, true⟩,
      ⟨.gt, false, true⟩} 3 = 24 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.2 3, count_eq_fintype_card]
  decide

private abbrev singleBarPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.gt, false, true⟩}

private abbrev prefixBarPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, false, true⟩, ⟨.gt, false, true⟩}

-- Enumerate the length-three avoiders of each triple independently and check the public
-- equivalence at that length.
example : signedInvAvoidCount singleBarPatterns 3 = 34 := by
  rw [count_eq_fintype_card]
  decide

example : signedInvAvoidCount prefixBarPatterns 3 = 34 := by
  rw [count_eq_fintype_card]
  decide

example : signedInvAvoidCount singleBarPatterns 3 = signedInvAvoidCount prefixBarPatterns 3 :=
  congrFun signedInvSeq_wilf_b1b0_b0b0_1b0 3

-- Copy the bar on magnitude 1 across a gap, but not past the larger entry.
example :
    let e : Fin 6 → ℕ × Bool :=
      ![(0, false), (1, false), (0, false), (1, true), (2, false), (1, false)]
    let f : Fin 6 → ℕ × Bool :=
      ![(0, false), (1, true), (0, false), (1, true), (2, false), (1, false)]
    let g : Fin 6 → ℕ × Bool :=
      ![(0, false), (1, true), (0, false), (1, true), (2, false), (1, true)]
    (∀ p ∈ singleBarPatterns, ¬ SignedInvSeqContains e p) ∧
    SignedInvSeqContains e ⟨.eq, false, true⟩ ∧
    (∀ p ∈ prefixBarPatterns, ¬ SignedInvSeqContains f p) ∧
    SignedInvSeqContains f ⟨.eq, true, true⟩ ∧
    SignedInvSeqContains g ⟨.gt, false, true⟩ := by
  simp only [signedInvSeqContains_iff]
  decide

private abbrev firstPlainPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private abbrev lastPlainPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

-- Enumerate each side independently at length three.
example : signedInvAvoidCount firstPlainPatterns 3 = 17 := by
  rw [count_eq_fintype_card]
  decide

example : signedInvAvoidCount lastPlainPatterns 3 = 17 := by
  rw [count_eq_fintype_card]
  decide

example : signedInvAvoidCount firstPlainPatterns 3 = signedInvAvoidCount lastPlainPatterns 3 :=
  congrFun signedInvSeq_wilf_b10_b00_0b1_00 3

-- With three occurrences of 0, only the last becomes unbarred; magnitude 1 is unchanged.
example :
    let e : Fin 4 → ℕ × Bool := ![(0, false), (1, false), (0, true), (0, true)]
    let f : Fin 4 → ℕ × Bool := ![(0, true), (1, false), (0, true), (0, false)]
    (∀ i, (e i).1 ≤ i) ∧ (∀ i, (f i).1 ≤ i) ∧
    (∀ p ∈ firstPlainPatterns, ¬ SignedInvSeqContains e p) ∧
    (∀ p ∈ lastPlainPatterns, ¬ SignedInvSeqContains f p) ∧
    SignedInvSeqContains e ⟨.eq, false, true⟩ ∧ SignedInvSeqContains f ⟨.eq, true, false⟩ := by
  simp only [signedInvSeqContains_iff]
  decide

end MetaMathlibExt.signedInvSeq_wilf_b1b0_b0b1_b0b0_1b0.Tests
