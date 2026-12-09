/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceEraseFrobeniusEqIff

/-!
# Examples of Frobenius invariance under deletion

Interior deletions can preserve or change the Frobenius number; deleting a redundant
last generator preserves it. The first generator cannot be deleted in these examples
while keeping gcd one.

Edgar Federico Elizeche and Amitabha Tripathi, *A Note on Deletions from Compound
Sequences That Leave the Frobenius Number Invariant*, INTEGERS 25 (2025), Article A6,
Theorem 4.
-/

namespace MathlibExtTest.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceEraseFrobeniusEqIff

open MetaMathlibExt Finset

private def aInterior (i : ℕ) : ℕ := if i = 1 then 2 else 3
private def aRedundantInterior (i : ℕ) : ℕ := if i = 1 then 1 else 2
private def aRedundantLast (i : ℕ) : ℕ := if i = 1 then 2 else 1
private def bInterior (i : ℕ) : ℕ := if i = 1 then 5 else 7
private def bRedundant (i : ℕ) : ℕ := if i = 1 then 3 else 5

private def commonFrobenius (G H : Finset ℕ) : Prop :=
  ∃ F : ℤ,
    IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure (G : Set ℕ), (s : ℤ) ≠ m} F ∧
    IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure (H : Set ℕ), (s : ℤ) ≠ m} F

example : ¬ commonFrobenius {6, 35} {6, 15, 35} := by
  have h := compoundSequence_erase_frobenius_eq_iff 2 aInterior bInterior
    (by decide) (by decide) 1 (by decide) (by decide)
  have hG : ((range 3).erase 1).image (compoundSequence 2 aInterior bInterior) =
      {6, 35} := by decide
  have hH : (range 3).image (compoundSequence 2 aInterior bInterior) =
      {6, 15, 35} := by decide
  rw [hG, hH] at h
  exact h.not.mpr (by decide)

example : commonFrobenius {2, 15} {2, 6, 15} := by
  have h := compoundSequence_erase_frobenius_eq_iff 2 aRedundantInterior bRedundant
    (by decide) (by decide) 1 (by decide) (by decide)
  have hG : ((range 3).erase 1).image (compoundSequence 2 aRedundantInterior bRedundant) =
      {2, 15} := by decide
  have hH : (range 3).image (compoundSequence 2 aRedundantInterior bRedundant) =
      {2, 6, 15} := by decide
  rw [hG, hH] at h
  exact h.mpr (by decide)

example : commonFrobenius {2, 3} {2, 3, 15} := by
  have h := compoundSequence_erase_frobenius_eq_iff 2 aRedundantLast bRedundant
    (by decide) (by decide) 2 (by decide) (by decide)
  have hG : ((range 3).erase 2).image (compoundSequence 2 aRedundantLast bRedundant) =
      {2, 3} := by decide
  have hH : (range 3).image (compoundSequence 2 aRedundantLast bRedundant) = {2, 3, 15} := by decide
  rw [hG, hH] at h
  exact h.mpr (by decide)

example : ((range 3).erase 0).gcd (compoundSequence 2 aInterior bInterior) = 5 := by decide

private def indecomposables (C : Finset ℕ) : Set ℕ :=
  let S := AddSubmonoid.closure (C : Set ℕ)
  {s | s ∈ S ∧ s ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, x + y = s → x = 0 ∨ y = 0}

-- The subset {2, 3} preserves the Frobenius number of {2, 3, 15} and has the least size.
example : indecomposables {2, 3, 15} = (({2, 3} : Finset ℕ) : Set ℕ) := by
  let C := (range (2 + 1)).image (compoundSequence 2 aRedundantLast bRedundant)
  have hC : C = {2, 3, 15} := by decide
  have hsubset : ({2, 3} : Finset ℕ) ⊆ C := by rw [hC]; decide
  have hG : ((range (2 + 1)).erase 2).image
      (compoundSequence 2 aRedundantLast bRedundant) = {2, 3} := by decide
  have hF : commonFrobenius {2, 3} C := by
    have h := (compoundSequence_erase_frobenius_eq_iff 2 aRedundantLast bRedundant
      (by decide) (by decide) 2 (by decide) (by decide)).mpr (by decide)
    rwa [hG] at h
  have hd : (indecomposables C).ncard = 2 :=
    (compoundSequence_embeddingDimension 2 aRedundantLast bRedundant (by decide) (by decide)).trans
      (by decide)
  have h := compoundSequence_minimal_generating_set_least 2 aRedundantLast bRedundant
    (by decide) (by decide)
  have hcard : ({2, 3} : Finset ℕ).card = (indecomposables C).ncard :=
    (show ({2, 3} : Finset ℕ).card = 2 by decide).trans hd.symm
  have heq : (({2, 3} : Finset ℕ) : Set ℕ) = indecomposables C :=
    (h.2 {2, 3} hsubset hF).2 hcard
  simpa only [hC] using heq.symm

end MathlibExtTest.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceEraseFrobeniusEqIff
