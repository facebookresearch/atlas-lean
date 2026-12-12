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

end MathlibExtTest.NumberTheory.CompoundSequenceFrobeniusCompoundSequenceEraseFrobeniusEqIff
