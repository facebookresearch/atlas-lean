/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0

/-!
# Tests for the five-pattern Wilf-equivalence

These tests distinguish the two equal-letter patterns using positive barred values,
interleaved unbarred entries, and repeated and increasing barred entries. They also check
words without bars and transfer the independently enumerated count at length four.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 15.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0

open MetaMathlibExt

private abbrev forbidden (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, b⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, true⟩, ⟨.gt, false, true⟩}

example (b : Bool) :
    let e : Fin 6 → ℕ × Bool :=
      ![(0, false), (1, true), (2, true), (0, false),
        (if b then 1 else 2, b.not), (3, true)]
    (∀ i, (e i).1 ≤ i) ∧ (∀ p ∈ forbidden b, ¬ SignedInvSeqContains e p) ∧
      SignedInvSeqContains e ⟨.eq, true, b.not⟩ := by
  cases b <;> unfold SignedInvSeqContains <;> decide

example (b : Bool) :
    let e : Fin 4 → ℕ × Bool := ![(0, false), (1, false), (2, false), (3, false)]
    (∀ i, (e i).1 ≤ i) ∧ (∀ p ∈ forbidden b, ¬ SignedInvSeqContains e p) := by
  cases b <;> unfold SignedInvSeqContains <;> decide

example : signedInvAvoidCount (forbidden false) 4 = 72 ∧
    signedInvAvoidCount (forbidden true) 4 = 72 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b00_b01_0b0_1b0 4, and_self]
  let word (a : (i : Fin 4) → Fin (i.val + 1) × Bool) (i : Fin 4) : ℕ × Bool :=
    ((a i).1.val, (a i).2)
  let good (a : (i : Fin 4) → Fin (i.val + 1) × Bool) :=
    ∀ p ∈ forbidden false, ¬ SignedInvSeqContains (word a) p
  let equiv : {e : Fin 4 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ forbidden false, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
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

end SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0

end MathlibExtTest.Combinatorics.Enumerative
