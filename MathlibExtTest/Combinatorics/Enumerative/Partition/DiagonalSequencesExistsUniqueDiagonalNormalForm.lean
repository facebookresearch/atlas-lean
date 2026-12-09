/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesExistsUniqueDiagonalNormalForm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Multinomial

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesExistsUniqueDiagonalNormalForm

open MetaMathlibExt

-- The partition (3, 1) of 4, with diagonal sequence (0, 1, 2, 1, 0, ...).
private def p31 : Nat.Partition 4 := ⟨{3, 1}, by decide, by decide⟩

-- One copy of 1 past the staircase, no copy of 2.
private def s31 : ℕ → ℕ := fun k => if k = 1 then 1 else 0

-- The diagonal sequence of (3, 1) is the normal form for q = 2 and s31.
theorem seq_three_one :
    diagonalSequence ({3, 1} : Multiset ℕ) =
      diagonalOfList (diagonalNormalForm 2 s31) := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 => decide
  | j + 5 =>
    have hnf : diagonalNormalForm 2 s31 = [1, 2, 1] := by decide
    have hRHS : diagonalOfList (diagonalNormalForm 2 s31) (j + 5) = 0 := by
      rw [hnf, diagonalOfList,
        List.getD_eq_default _ _ (by rw [show (0 :: [1, 2, 1]).length = 4 from rfl]; omega)]
    have hLHS : diagonalSequence ({3, 1} : Multiset ℕ) (j + 5) = 0 := by
      rw [diagonalSequence, Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      have hmem := Finset.mem_Icc.mp hi
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.countP_cons,
        Multiset.countP_zero]
      split_ifs <;> omega
    rw [hLHS, hRHS]

-- The size equation holds on the nose for q = 2 and these multiplicities.
example : 2 * (2 + 1) / 2 + ∑ k ∈ Finset.Icc 1 2, k * s31 k = 4 := by decide

-- Any normal form for the diagonal sequence of (3, 1) is the one above.
theorem unique_three_one (q' : ℕ) (s' : ℕ → ℕ) (hq' : 0 < q')
    (hseq : diagonalSequence p31.parts =
      diagonalOfList (diagonalNormalForm q' s')) :
    q' = 2 ∧ s' 1 = 1 ∧ s' 2 = 0 := by
  obtain ⟨q, -, s, -, -, huniq⟩ :=
    exists_unique_diagonalNormalForm (show 0 < 4 by norm_num) p31
  have hbase : diagonalSequence p31.parts =
      diagonalOfList (diagonalNormalForm 2 s31) := seq_three_one
  obtain ⟨hq2, hs2⟩ := huniq 2 s31 (by norm_num) hbase
  obtain ⟨hqq, hss⟩ := huniq q' s' hq' hseq
  subst hq2
  refine ⟨hqq, ?_, ?_⟩
  · have h1 := hss 1 (by decide : 1 ∈ Finset.Icc 1 2)
    have g1 := hs2 1 (by decide : 1 ∈ Finset.Icc 1 2)
    have e1 : s31 1 = 1 := rfl
    omega
  · have h2 := hss 2 (by decide : 2 ∈ Finset.Icc 1 2)
    have g2 := hs2 2 (by decide : 2 ∈ Finset.Icc 1 2)
    have e2 : s31 2 = 0 := rfl
    omega

end MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesExistsUniqueDiagonalNormalForm
