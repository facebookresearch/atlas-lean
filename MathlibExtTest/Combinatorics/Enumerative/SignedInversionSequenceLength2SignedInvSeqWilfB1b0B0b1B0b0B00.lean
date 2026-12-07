/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00

/-! # Tests for four Wilf-equivalent sets of four signed patterns -/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00

open MetaMathlibExt

private abbrev setB1 : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩}

private abbrev setB2 : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, true⟩}

private abbrev setB3 : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, true⟩}

private abbrev setB4 : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, true⟩}

-- The bar sits at the last occurrence of `0`: this word avoids B₁ but contains `0b0`.
example :
    let e : Fin 3 → ℕ × Bool := ![(0, false), (1, false), (0, true)]
    (∀ p ∈ setB1, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.eq, false, true⟩ := by
  unfold SignedInvSeqContains
  decide

-- The bar sits at the first occurrence of `0`: this word avoids B₂ but contains `b00`.
example :
    let e : Fin 3 → ℕ × Bool := ![(0, true), (1, false), (0, false)]
    (∀ p ∈ setB2, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.eq, true, false⟩ := by
  unfold SignedInvSeqContains
  decide

-- A single bar of magnitude `1`: this word avoids B₃ but contains `b10`.
example :
    let e : Fin 3 → ℕ × Bool := ![(1, true), (0, false), (0, false)]
    (∀ p ∈ setB3, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.gt, true, false⟩ := by
  unfold SignedInvSeqContains
  decide

-- Two bars of distinct magnitudes: this word avoids B₄ but contains `b0b1`.
example :
    let e : Fin 3 → ℕ × Bool := ![(0, true), (1, true), (2, false)]
    (∀ p ∈ setB4, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.lt, true, true⟩ := by
  unfold SignedInvSeqContains
  decide

-- Count all bounded words at length three and transfer the result across the equivalences.
example : signedInvAvoidCount setB1 3 = 18 ∧ signedInvAvoidCount setB2 3 = 18 ∧
    signedInvAvoidCount setB3 3 = 18 ∧ signedInvAvoidCount setB4 3 = 18 := by
  have h18 : signedInvAvoidCount setB4 3 = 18 := by
    let word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
      ((a i).1.val, (a i).2)
    let good (a) := ∀ p ∈ setB4, ¬ SignedInvSeqContains (word a) p
    let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
        ∀ p ∈ setB4, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
      toFun := fun ⟨e, bound, avoids⟩ =>
        ⟨fun i => (⟨(e i).1, Nat.lt_succ_of_le (bound i)⟩, (e i).2), avoids⟩
      invFun := fun a => ⟨word a.val, fun i => Nat.le_of_lt_succ (a.val i).1.isLt, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let : DecidablePred good := fun a => by
      unfold good SignedInvSeqContains
      infer_instance
    rw [signedInvAvoidCount, Nat.card_congr equiv, Nat.card_eq_fintype_card]
    decide
  obtain ⟨h12, h23, h34⟩ := signedInvSeq_wilf_b1b0_b0b1_b0b0_b00
  simp only [setB1, setB2, setB3, setB4]
  rw [congrFun h12 3, congrFun h23 3, congrFun h34 3]
  exact ⟨h18, h18, h18, h18⟩

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00
