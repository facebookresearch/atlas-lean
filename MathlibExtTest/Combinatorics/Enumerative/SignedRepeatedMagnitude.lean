/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedRepeatedMagnitude

/-! # A length-two check on the extra pattern set in Theorem 12 -/

namespace MetaMathlibExt.BarEndpointsTest

private abbrev LeftSet : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
    ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}

private abbrev RightSet : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
    ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}

private abbrev ExtraSet : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, true⟩, ⟨.gt, false, true⟩}

-- Work with the finite type of bounded digits instead of counting through the theorem
-- under test. At length two it has eight elements; at length four it has 384.
private abbrev Digits (n : ℕ) := (i : Fin n) → Fin (i.val + 1) × Bool

private abbrev asWord {n : ℕ} (a : Digits n) (i : Fin n) : ℕ × Bool :=
  ((a i).1.val, (a i).2)

private instance {n : ℕ} (w : Fin n → ℕ × Bool) (p : SignedPattern2) :
    Decidable (SignedInvSeqContains w p) := by unfold SignedInvSeqContains; infer_instance

private abbrev Codes (P : Finset SignedPattern2) (n : ℕ) :=
  {a : Digits n // ∀ p ∈ P, ¬ SignedInvSeqContains (asWord a) p}

private lemma enumerate (P : Finset SignedPattern2) (n : ℕ) :
    signedInvAvoidCount P n = Fintype.card (Codes P n) := by
  rw [signedInvAvoidCount_eq_card, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨w, hb, ha⟩ ↦ ⟨fun i ↦ (⟨(w i).1, Nat.lt_succ_of_le (hb i)⟩, (w i).2), ha⟩
    invFun := fun a ↦ ⟨asWord a.val, fun i ↦ Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

-- Count all three printed sets independently; the last one is not in the wanted.
example : signedInvAvoidCount LeftSet 2 = 4 ∧ signedInvAvoidCount RightSet 2 = 4 ∧
    signedInvAvoidCount ExtraSet 2 = 5 := by
  simp only [enumerate]; decide

-- At length four the four retained pairs have four different counts.
example : signedInvAvoidCount LeftSet 4 = 49 ∧
    signedInvAvoidCount RightSet 4 = 49 := by
  simp only [enumerate]; decide +kernel

example : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} 4 = 73 ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
      ⟨.eq, true, true⟩, ⟨.eq, false, true⟩} 4 = 73 := by
  simp only [enumerate]; decide +kernel

example : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.gt, false, true⟩} 4 = 74 ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} 4 = 74 := by
  simp only [enumerate]; decide +kernel

example : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.eq, false, false⟩} 4 = 43 ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.lt, true, true⟩,
      ⟨.eq, false, true⟩, ⟨.eq, false, false⟩} 4 = 43 := by
  simp only [enumerate]; decide +kernel

end MetaMathlibExt.BarEndpointsTest
