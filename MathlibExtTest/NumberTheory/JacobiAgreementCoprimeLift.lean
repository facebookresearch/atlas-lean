/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.JacobiAgreementCoprimeLift

open MetaMathlibExt

-- The input residue has Jacobi symbol `(-1) * (-1) = 1` modulo `5 * 7`.
private theorem three_mem_jacobiOneSet : (3 : ZMod 35) ∈ jacobiOneSet 35 := by
  apply mem_jacobiOneSet_iff.mpr
  refine ⟨(ZMod.isUnit_iff_coprime 3 35).mpr (by decide), ?_⟩
  rw [show (3 : ZMod 35).val = 3 by decide]
  norm_num

-- For `p = p' = 3`, `73` has residue `1` modulo `3` and residue `3` modulo `35`.
example : (3 : ZMod 35) ∈ jacobiOneSet 35 ∧
    (73 : ZMod 105) ∈ jacobiEqSet 105 3 ∧
    ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) 73 = 3 := by
  refine ⟨three_mem_jacobiOneSet, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 73 105).mpr (by decide)
  · rw [show (73 : ZMod 105).val = 73 by decide]
    calc
      jacobiSym 73 105 = 1 := by norm_num
      _ = jacobiSym 73 3 := by norm_num
  · change ZMod.castHom _ (ZMod 35) ((73 : ℕ) : ZMod 105) = ((3 : ℕ) : ZMod 35)
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']

-- For `p = 3` and `p' = 5`, the lift `38` has both symbols equal to `-1`.
example : (3 : ZMod 35) ∈ jacobiOneSet 35 ∧
    (38 : ZMod 105) ∈ jacobiEqSet 105 5 ∧
    ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) 38 = 3 := by
  refine ⟨three_mem_jacobiOneSet, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 38 105).mpr (by decide)
  · rw [show (38 : ZMod 105).val = 38 by decide]
    calc
      jacobiSym 38 105 = -1 := by norm_num
      _ = jacobiSym 38 5 := by norm_num
  · change ZMod.castHom _ (ZMod 35) ((38 : ℕ) : ZMod 105) = ((3 : ℕ) : ZMod 35)
    rw [map_natCast, ZMod.natCast_eq_natCast_iff']

-- The lift with residue `1` modulo `3` does not work for `p' = 5`.
example : (73 : ZMod 105) ∉ jacobiEqSet 105 5 := by
  rw [mem_jacobiEqSet_iff]
  rintro ⟨_, h⟩
  rw [show (73 : ZMod 105).val = 73 by decide] at h
  norm_num at h

-- Client check with the same input in the distinct-prime case.
example : ∃ x ∈ jacobiEqSet 105 5, ZMod.castHom (by decide : 35 ∣ 105) (ZMod 35) x = 3 :=
  jacobi_kernel_subset_image_jacobi_eq_legendre 105 3 5 (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) 3 three_mem_jacobiOneSet

-- For `p' = 7`, `q = 11`, the admissible weights reduce to nonzero squares modulo 11.
-- Check this from the symbol values and coprimality, not from the CRT lifting proof.
private lemma agreement_residue_eleven (a : ZMod 77) (ha : a ∈ jacobiEqSet 77 7) :
    ZMod.castHom (by decide : 11 ∣ 77) (ZMod 11) a ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) := by
  obtain ⟨hu, hj⟩ := mem_jacobiEqSet_iff.mp ha
  have hcop : a.val.Coprime 77 := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have h : ∀ i : Fin 77, i.val.Coprime 77 → jacobiSym i.val 77 = jacobiSym i.val 7 →
      (i.val : ZMod 11) ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) := by
    intro i
    fin_cases i <;> intro hc hj
    all_goals first | decide | norm_num at *
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  exact h ⟨a.val, a.val_lt⟩ hcop hj

-- The bad triple has CRT coordinates (1, 0), (0, 1), (0, 1) modulo (7, 11).
-- The first term cannot be selected modulo 7; modulo 11 neither a nonzero square
-- nor a sum of two nonzero squares can vanish.
example : ¬ ∃ I : Finset (Fin 3), I.Nonempty ∧ ∃ a : Fin 3 → ZMod 77,
    (∀ i ∈ I, a i ∈ jacobiEqSet 77 7) ∧ ∑ i ∈ I, a i * ![22, 56, 56] i = 0 := by
  rintro ⟨I, hI, a, ha, hsum⟩
  let f := ZMod.castHom (by decide : 7 ∣ 77) (ZMod 7)
  let g := ZMod.castHom (by decide : 11 ∣ 77) (ZMod 11)
  have hf (i : Fin 3) : f (![22, 56, 56] i : ZMod 77) = ![1, 0, 0] i := by
    fin_cases i <;> decide
  have hg (i : Fin 3) : g (![22, 56, 56] i : ZMod 77) = ![0, 1, 1] i := by
    fin_cases i <;> decide
  have hs₇ : ∑ i ∈ I, f (a i) * ![1, 0, 0] i = 0 := by
    simpa only [map_sum, map_mul, hf, map_zero] using congrArg f hsum
  have hs₁₁ : ∑ i ∈ I, g (a i) * ![0, 1, 1] i = 0 := by
    simpa only [map_sum, map_mul, hg, map_zero] using congrArg g hsum
  have hb (i : Fin 3) (hi : i ∈ I) : g (a i) ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) :=
    agreement_residue_eleven (a i) (ha i hi)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : (0 : Fin 3) ∉ I := by
    intro h0
    rw [Finset.sum_eq_single_of_mem 0 h0] at hs₇
    · exact (((mem_jacobiEqSet_iff.mp (ha 0 h0)).1.map f).ne_zero) (by simpa using hs₇)
    · intro i _ hi
      fin_cases i <;> simp_all
  have hcases : I = {1} ∨ I = {2} ∨ I = {1, 2} :=
    (by decide : ∀ J : Finset (Fin 3), J.Nonempty → 0 ∉ J → J = {1} ∨ J = {2} ∨ J = {1, 2}) I hI h0
  have hnz : ∀ r ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), r ≠ 0 := by decide
  have hadd : ∀ r ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)),
      ∀ s ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), r + s ≠ 0 := by decide
  rcases hcases with rfl | rfl | rfl
  · exact hnz _ (hb 1 (by simp)) (by simpa using hs₁₁)
  · exact hnz _ (hb 2 (by simp)) (by simpa using hs₁₁)
  · exact hadd _ (hb 1 (by simp)) _ (hb 2 (by simp)) (by simpa using hs₁₁)

private lemma one_mem_agreement : (1 : ZMod 77) ∈ jacobiEqSet 77 7 :=
  mem_jacobiEqSet_iff.mpr ⟨isUnit_one, by rw [show (1 : ZMod 77).val = 1 by decide]; simp⟩

-- Add a term of CRT coordinates (-1, 0). The two terms with zero second coordinate cancel.
example : ∃ I : Finset (Fin 4), I.Nonempty ∧ ∃ a : Fin 4 → ZMod 77,
    (∀ i ∈ I, a i ∈ jacobiEqSet 77 7) ∧ ∑ i ∈ I, a i * ![22, 56, 56, 55] i = 0 :=
  ⟨{0, 3}, by decide, fun _ => 1, fun _ _ => one_mem_agreement, by decide⟩

-- In the three-term `p'`-zero subword, weights (1, 1, 9) sum to zero modulo 11.
example : ∃ I : Finset (Fin 4), I.Nonempty ∧ ∃ a : Fin 4 → ZMod 77,
    (∀ i ∈ I, a i ∈ jacobiEqSet 77 7) ∧ ∑ i ∈ I, a i * ![22, 56, 56, 56] i = 0 := by
  refine ⟨{1, 2, 3}, by decide, ![1, 1, 1, 9], ?_, by decide⟩
  have h9 : (9 : ZMod 77) ∈ jacobiEqSet 77 7 := by
    refine mem_jacobiEqSet_iff.mpr ⟨(ZMod.isUnit_iff_coprime 9 77).mpr (by decide), ?_⟩
    rw [show (9 : ZMod 77).val = 9 by decide]
    norm_num
  intro i _
  fin_cases i <;> first | exact one_mem_agreement | exact h9

-- Client at the smallest pair of distinct primes allowed by the statement.
example (x : Fin 4 → ZMod 77) : ∃ I : Finset (Fin 4), I.Nonempty ∧
    ∃ a : Fin 4 → ZMod 77, (∀ i ∈ I, a i ∈ jacobiEqSet 77 7) ∧ ∑ i ∈ I, a i * x i = 0 :=
  (jacobi_eq_legendre_davenport_constant_two_primes 7 11 (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide)).1.2 x
