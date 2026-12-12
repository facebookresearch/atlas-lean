/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesDiagonalClassClassificationCardLeThree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

/-!
# Tests for diagonal classes of size at most three

Concrete partitions exercise the singleton class, both alternatives for a class of size two,
and all three alternatives for a class of size three in Corollary 7 (1)–(3) of Michael Neubauer
and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25 (2025), Article A60.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesDiagonalClassClassificationCardLeThree

open MetaMathlibExt

private def staircase : Nat.Partition 6 := Nat.Partition.ofMultiset {3, 2, 1}
private def twoFamily : Nat.Partition 13 := Nat.Partition.ofMultiset {7, 3, 2, 1}
private def twoExceptional : Nat.Partition 2 := Nat.Partition.ofMultiset {2}
private def threeFamily : Nat.Partition 16 := Nat.Partition.ofMultiset {7, 6, 2, 1}
private def threeOne : Nat.Partition 4 := Nat.Partition.ofMultiset {3, 1}
private def threeTwo : Nat.Partition 5 := Nat.Partition.ofMultiset {3, 2}

example : diagonalSequence staircase.parts = diagonalOfList [1, 2, 3] ∧
    (diagonalClass staircase).image (·.parts) = {{3, 2, 1}} := by
  have hc : (diagonalClass staircase).card = 1 := by
    rw [card_diagonalClass_eq_prod_choose _ 3 3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    rfl
  obtain ⟨q, hq, hsize, hd, hclass⟩ :=
    (diagonalClass_classification_card_le_three (by decide) staircase).1 hc
  have hqbound : q ≤ 3 := by
    by_contra h
    have hchoose := Nat.choose_le_choose 2 (show 5 ≤ q + 1 by omega)
    change 10 ≤ (q + 1).choose 2 at hchoose
    omega
  have hq3 : q = 3 := by
    interval_cases q <;> first | rfl | norm_num [Nat.choose] at hsize
  subst q
  simpa [List.range'_succ, ← Multiset.cons_coe] using And.intro hd hclass

example : diagonalSequence twoFamily.parts = diagonalOfList [1, 2, 3, 4, 1, 1, 1] ∧
    (diagonalClass twoFamily).image (·.parts) = {{7, 3, 2, 1}, {4, 3, 2, 1, 1, 1, 1}} := by
  have hc : (diagonalClass twoFamily).card = 2 := by
    rw [card_diagonalClass_eq_prod_choose _ 4 7 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rcases (diagonalClass_classification_card_le_three (by decide) twoFamily).2.1 hc with
    ⟨q, k, hq, hk, hsize, hd, hclass⟩ | ⟨hsize, _⟩
  · have hqbound : q ≤ 4 := by
      by_contra h
      have hchoose := Nat.choose_le_choose 2 (show 6 ≤ q + 1 by omega)
      change 15 ≤ (q + 1).choose 2 at hchoose
      omega
    interval_cases q
    · have hk12 : k = 12 := by norm_num [Nat.choose] at hsize; omega
      subst k
      exact False.elim ((by decide +kernel : diagonalSequence twoFamily.parts 2 ≠
        diagonalOfList (List.range' 1 1 ++ List.replicate 12 1) 2) (congrFun hd 2))
    · have hk10 : k = 10 := by norm_num [Nat.choose] at hsize; omega
      subst k
      exact False.elim ((by decide +kernel : diagonalSequence twoFamily.parts 3 ≠
        diagonalOfList (List.range' 1 2 ++ List.replicate 10 1) 3) (congrFun hd 3))
    · have hk7 : k = 7 := by norm_num [Nat.choose] at hsize; omega
      subst k
      exact False.elim ((by decide +kernel : diagonalSequence twoFamily.parts 4 ≠
        diagonalOfList (List.range' 1 3 ++ List.replicate 7 1) 4) (congrFun hd 4))
    · have hk3 : k = 3 := by norm_num [Nat.choose] at hsize; omega
      subst k
      simpa [List.range'_succ, ← Multiset.cons_coe] using And.intro hd hclass
  · norm_num [Nat.choose] at hsize

example : diagonalSequence twoExceptional.parts = diagonalOfList [1, 1] ∧
    (diagonalClass twoExceptional).image (·.parts) = {{2}, {1, 1}} := by
  have hc : (diagonalClass twoExceptional).card = 2 := by
    rw [card_diagonalClass_eq_prod_choose _ 1 2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rcases (diagonalClass_classification_card_le_three (by decide) twoExceptional).2.1 hc with
    ⟨q, k, hq, hk, hsize, _⟩ | ⟨_, hd, hclass⟩
  · have hchoose := Nat.choose_le_choose 2 (show 2 ≤ q + 1 by omega)
    change 1 ≤ (q + 1).choose 2 at hchoose
    omega
  · exact ⟨hd, hclass⟩

example : diagonalSequence threeFamily.parts = diagonalOfList [1, 2, 3, 4, 2, 2, 2] ∧
    (diagonalClass threeFamily).image (·.parts) =
      {{7, 6, 2, 1}, {4, 3, 2, 2, 2, 2, 1}, {7, 3, 2, 1, 1, 1, 1}} := by
  have hc : (diagonalClass threeFamily).card = 3 := by
    rw [card_diagonalClass_eq_prod_choose _ 4 7 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rcases (diagonalClass_classification_card_le_three (by decide) threeFamily).2.2 hc with
    ⟨q, k, hq, hk, hsize, hd, hclass⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
  · have hqbound : q ≤ 4 := by
      by_contra h
      have hchoose := Nat.choose_le_choose 2 (show 6 ≤ q + 1 by omega)
      change 15 ≤ (q + 1).choose 2 at hchoose
      omega
    interval_cases q
    · norm_num [Nat.choose] at hsize
      omega
    · have hk5 : k = 5 := by norm_num [Nat.choose] at hsize; omega
      subst k
      exact False.elim ((by decide +kernel : diagonalSequence threeFamily.parts 4 ≠
        diagonalOfList (List.range' 1 3 ++ List.replicate 5 2) 4) (congrFun hd 4))
    · have hk3 : k = 3 := by norm_num [Nat.choose] at hsize; omega
      subst k
      simpa [List.range'_succ, ← Multiset.cons_coe] using And.intro hd hclass
  · exact False.elim ((by decide +kernel : diagonalSequence threeFamily.parts 4 ≠
      diagonalOfList [1, 2, 1] 4) (congrFun hd 4))
  · exact False.elim ((by decide +kernel : diagonalSequence threeFamily.parts 4 ≠
      diagonalOfList [1, 2, 2] 4) (congrFun hd 4))

example : diagonalSequence threeOne.parts = diagonalOfList [1, 2, 1] ∧
    (diagonalClass threeOne).image (·.parts) = {{3, 1}, {2, 2}, {2, 1, 1}} := by
  have hc : (diagonalClass threeOne).card = 3 := by
    rw [card_diagonalClass_eq_prod_choose _ 2 3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rcases (diagonalClass_classification_card_le_three (by decide) threeOne).2.2 hc with
    ⟨q, k, hq, hk, hsize, _⟩ | ⟨hd, hclass⟩ | ⟨hd, _⟩
  · have hchoose := Nat.choose_le_choose 2 (show 3 ≤ q + 1 by omega)
    change 3 ≤ (q + 1).choose 2 at hchoose
    omega
  · exact ⟨hd, hclass⟩
  · exact False.elim ((by decide +kernel : diagonalSequence threeOne.parts 3 ≠
      diagonalOfList [1, 2, 2] 3) (congrFun hd 3))

example : diagonalSequence threeTwo.parts = diagonalOfList [1, 2, 2] ∧
    (diagonalClass threeTwo).image (·.parts) = {{3, 2}, {3, 1, 1}, {2, 2, 1}} := by
  have hc : (diagonalClass threeTwo).card = 3 := by
    rw [card_diagonalClass_eq_prod_choose _ 2 3 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  rcases (diagonalClass_classification_card_le_three (by decide) threeTwo).2.2 hc with
    ⟨q, k, hq, hk, hsize, _⟩ | ⟨hd, _⟩ | ⟨hd, hclass⟩
  · have hchoose := Nat.choose_le_choose 2 (show 3 ≤ q + 1 by omega)
    change 3 ≤ (q + 1).choose 2 at hchoose
    omega
  · exact False.elim ((by decide +kernel : diagonalSequence threeTwo.parts 3 ≠
      diagonalOfList [1, 2, 1] 3) (congrFun hd 3))
  · exact ⟨hd, hclass⟩

end MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesDiagonalClassClassificationCardLeThree
