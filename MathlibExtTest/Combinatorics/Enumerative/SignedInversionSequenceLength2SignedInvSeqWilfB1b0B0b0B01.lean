/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01

/-! # Tests for the Wilf-equivalence of Lemma 6 -/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01

open MetaMathlibExt

private abbrev leftPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩}

private abbrev rightPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩}

-- The all-zero word with a single leading bar avoids the left set but not the right one,
-- while the fully barred all-zero word avoids the right set but not the left one.
example :
    let e : Fin 3 → ℕ × Bool := ![(0, true), (0, false), (0, false)]
    let f : Fin 3 → ℕ × Bool := ![(0, true), (0, true), (0, true)]
    (∀ p ∈ leftPatterns, ¬ SignedInvSeqContains e p) ∧ SignedInvSeqContains e ⟨.eq, true, false⟩ ∧
    (∀ p ∈ rightPatterns, ¬ SignedInvSeqContains f p) ∧
      SignedInvSeqContains f ⟨.eq, true, true⟩ := by
  unfold SignedInvSeqContains
  decide

-- Enumerate the 48 signed inversion sequences at length three and transfer the count.
example : signedInvAvoidCount leftPatterns 3 = 23 ∧ signedInvAvoidCount rightPatterns 3 = 23 := by
  rw [← congrFun signedInvSeq_wilf_b1b0_b0b0_b01 3, and_self]
  let word (a : (i : Fin 3) → Fin (i.val + 1) × Bool) (i : Fin 3) : ℕ × Bool :=
    ((a i).1.val, (a i).2)
  let good (a) := ∀ p ∈ leftPatterns, ¬ SignedInvSeqContains (word a) p
  let equiv : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i) ∧
      ∀ p ∈ leftPatterns, ¬ SignedInvSeqContains e p} ≃ {a // good a} := {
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

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01
