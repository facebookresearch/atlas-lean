/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2MarkingWilf

open MetaMathlibExt

attribute [local irreducible] signedInvAvoidCount SignedInvSeqContains

private def strictWord (i : Fin 4) : ℕ × Bool :=
  match i.val with
  | 0 => (0, false)
  | 1 => (1, true)
  | 2 => (0, true)
  | _ => (1, false)

private def weakWord (i : Fin 4) : ℕ × Bool :=
  match i.val with
  | 0 => (0, false)
  | 1 => (1, true)
  | _ => (0, true)

-- The last entry changes from the ordinary maximum to the barred minimum.
-- The two endpoints have different magnitudes, so exchanging just the tags would fail.
example : SignedInvSeqContains strictWord ⟨.eq, true, false⟩ := by
  rw [signedInvSeqContains_iff]
  exact ⟨1, 3, by decide, rfl, rfl, rfl⟩

example : ¬ SignedInvSeqContains strictWord ⟨.eq, true, true⟩ := by
  rw [signedInvSeqContains_iff]
  decide

example : SignedInvSeqContains weakWord ⟨.eq, true, true⟩ := by
  rw [signedInvSeqContains_iff]
  exact ⟨2, 3, by decide, rfl, rfl, rfl⟩

example : ¬ SignedInvSeqContains weakWord ⟨.eq, true, false⟩ := by
  rw [signedInvSeqContains_iff]
  decide

example : ¬ SignedInvSeqContains strictWord ⟨.gt, true, false⟩ ∧
    ¬ SignedInvSeqContains strictWord ⟨.lt, true, true⟩ := by
  simp only [signedInvSeqContains_iff]
  decide

example : ¬ SignedInvSeqContains weakWord ⟨.gt, true, false⟩ ∧
    ¬ SignedInvSeqContains weakWord ⟨.lt, true, true⟩ := by
  simp only [signedInvSeqContains_iff]
  decide

-- Check the actual public theorem, without evaluating the noncomputable count.
example (n : ℕ) :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} n =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩} n :=
  congrFun signedInvSeq_wilf_b10_b0b1_b0b0 n
