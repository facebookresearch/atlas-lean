/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaGenFun

open MetaMathlibExt Polynomial

-- For i = 1 and j = 2 there is no one-letter word. The only two-letter word is 12.
private theorem firstOneCoefficientsAtTwo :
    PowerSeries.coeff 1 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1)) = 0 ∧
    PowerSeries.coeff 2 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1)) = X ^ 3 := by
  simp only [PowerSeries.coeff_mk]
  have h₁ : catalanGrowthAreaDist 1 2 1 = 0 := by
    simpa using (catalanGrowthAreaDist_succ 2 2 1 le_rfl (by decide) (by decide)).2
  have h₂ : catalanGrowthAreaDist 1 2 2 = X ^ 2 := by
    simpa using (catalanGrowthAreaDist_succ 2 2 2 le_rfl (by decide) le_rfl).2
  refine ⟨h₁, ?_⟩
  rw [(catalanGrowthAreaDist_succ 2 2 1 le_rfl (by decide) (by decide)).1,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton, h₁, h₂]
  simp [pow_succ, mul_assoc]

-- At the upper boundary i = j, the one-letter word contributes q^3.
example : PowerSeries.coeff 1 (PowerSeries.mk (fun n => catalanGrowthAreaDist n 3 3)) = X ^ 3 := by
  rw [PowerSeries.coeff_mk]
  simpa using (catalanGrowthAreaDist_succ 2 3 3 le_rfl (by decide) le_rfl).2

example : PowerSeries.mk (fun n => catalanGrowthAreaDist n 2 1) =
    PowerSeries.C (X ^ 3) * PowerSeries.X ^ 2 *
      catalanGrowthDen 0 * PowerSeries.invOfUnit (catalanGrowthDen 2) 1 :=
  catalanGrowthAreaDist_genFun 2 1 (by decide) (by decide)

-- At j = 2 there is no empty word; the eligible words of lengths one and two are 2, 12, 22.
example : PowerSeries.coeff 0 (PowerSeries.mk (fun n => areaDist (catalanGrowthWords n 2))) = 0 ∧
    PowerSeries.coeff 1 (PowerSeries.mk (fun n => areaDist (catalanGrowthWords n 2))) = X ^ 2 ∧
    PowerSeries.coeff 2 (PowerSeries.mk (fun n => areaDist (catalanGrowthWords n 2))) =
      X ^ 3 + X ^ 4 := by
  obtain ⟨h₁, h₁₂⟩ := firstOneCoefficientsAtTwo
  simp only [PowerSeries.coeff_mk] at h₁ h₁₂
  have h₂ : catalanGrowthAreaDist 1 2 2 = X ^ 2 := by
    simpa using (catalanGrowthAreaDist_succ 2 2 2 le_rfl (by decide) le_rfl).2
  have h₂₂ : catalanGrowthAreaDist 2 2 2 = X ^ 4 := by
    rw [(catalanGrowthAreaDist_succ 2 2 2 le_rfl (by decide) le_rfl).1]
    simp only [Nat.reduceSub, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2 + 1),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton,
      h₁, h₂, catalanGrowthAreaDist_first_gt (by decide : 2 < 3), zero_add, add_zero]
    rw [← pow_add]
  simp only [PowerSeries.coeff_mk, areaDist_catalanGrowthWords_eq_sum,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton,
    catalanGrowthAreaDist_length_zero, h₁, h₂, h₁₂, h₂₂, zero_add, and_self]

example : PowerSeries.mk (fun n => areaDist (catalanGrowthWords n 1)) =
    PowerSeries.invOfUnit (catalanGrowthDen 1) 1 *
      (PowerSeries.C X * PowerSeries.X * catalanGrowthDen 0) := by
  simpa using catalanGrowthWords_areaDist_genFun 1 le_rfl

-- Count from the allowed rises and last letter, independently of the generating function.
private theorem catalanWords_three : catalanWords 3 =
    {![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} := by
  ext w
  simp only [mem_catalanWords_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hpos, hfirst, hstep⟩
    have h0 := hfirst 0 rfl
    have h01 := hstep 0 1 rfl
    have h12 := hstep 1 2 rfl
    have h1 := hpos 1
    have h2 := hpos 2
    have he (a b : ℕ) (ha : w 1 = a) (hb : w 2 = b) : w = ![1, a, b] := by
      funext j
      fin_cases j
      · exact h0
      · exact ha
      · exact hb
    by_cases ha : w 1 = 1
    · by_cases hb : w 2 = 1
      · exact Or.inl (he 1 1 ha hb)
      · exact Or.inr (Or.inl (he 1 2 ha (by omega)))
    · have ha' : w 1 = 2 := by omega
      by_cases hb : w 2 = 1
      · exact Or.inr (Or.inr (Or.inl (he 2 1 ha' hb)))
      · by_cases hc : w 2 = 2
        · exact Or.inr (Or.inr (Or.inr (Or.inl (he 2 2 ha' hc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (he 2 3 ha' (by omega)))))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem ending_three (i : ℕ) : wordsEndingIn (catalanWords 3) i =
    Finset.filter (fun w : Fin 3 → ℕ => w 2 = i)
      {![1, 1, 1], ![1, 1, 2], ![1, 2, 1], ![1, 2, 2], ![1, 2, 3]} := by
  ext w
  rw [mem_wordsEndingIn_iff, Finset.mem_filter, catalanWords_three]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨by decide, h⟩⟩

-- There is no last letter at length zero. At length three the row is 2, 2, 1, then zero.
example : (wordsEndingIn (catalanWords 0) 1).card = 0 := by
  rw [Finset.card_eq_zero]
  ext w
  simp [mem_wordsEndingIn_iff]

example : (wordsEndingIn (catalanWords 3) 1).card = 2 ∧
    (wordsEndingIn (catalanWords 3) 2).card = 2 ∧
    (wordsEndingIn (catalanWords 3) 3).card = 1 ∧
    (wordsEndingIn (catalanWords 3) 4).card = 0 := by
  simp_rw [ending_three]
  decide

example : PowerSeries.coeff 3 (PowerSeries.X ^ 2 *
    PowerSeries.mk (fun n => (catalan n : ℤ)) ^ 2) = 2 := by
  rw [← catalanWordsEndingIn_genFun 2 (by decide), PowerSeries.coeff_mk, ending_three]
  decide
