/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Additive.PerfectCoverEvenTail
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

open MetaMathlibExt PerfectSubsetSumCover

private def x₀ : Fin 2 → ZMod 2 := ![1, 0]
private def x₁ : Fin 2 → ZMod 2 := ![0, 1]

private def s : Fin (2 + 2) → (Fin 2 → ZMod 2) × ZMod (2 ^ 2) :=
  ![(0, 1), (x₀, 1), (x₁, 0), (0, 2)]

-- In the two-odd-entry example the even tail consists of (x₁, 0) and (0, 2).
-- The empty subset represents zero; the full tail represents (x₁, 2).
example : coverCount (fun i : {i : Fin (2 + 2) // 2 ≤ i.val} => s i) 0 = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨∅, Finset.sum_empty, by decide⟩

example : coverCount (fun i : {i : Fin (2 + 2) // 2 ≤ i.val} => s i) (x₁, 2) = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨Finset.univ, by decide, by decide⟩

-- A one-entry perfect cover of ℤ₂ has an empty even tail, which still represents zero.
private def singleOdd : Fin (0 + 1) → (Fin 0 → ZMod 2) × ZMod (2 ^ 1) := fun _ => (0, 1)

example : coverCount (fun i : {i : Fin (0 + 1) // 1 ≤ i.val} => singleOdd i) 0 = 1 := by
  apply (coverCount_eq_one_iff _ _).mpr
  exact ⟨∅, Finset.sum_empty, by decide⟩

example : coverCount (fun i : {i : Fin (0 + 1) // 1 ≤ i.val} => singleOdd i) 0 = 1 := by
  have hs : IsPerfectMCover 1 singleOdd := by
    apply (coverCount_le_one_of_not_mem_oddCombinations (x := singleOdd) ?_).2
    · rw [Nat.card_eq_fintype_card]
      decide
    · intro i
      have hi : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        change i.val = 0
        omega
      subst i
      have hIio : Finset.Iio (0 : Fin (0 + 1)) = ∅ := by decide
      simp [hIio, singleOdd, oddCombinations_empty]
  exact perfectCover_even_tail_coverCount (m := 0) (n := 1) (k := 0)
    (by decide) hs (by decide) 0 (Submodule.zero_mem _) (by decide)
