/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomidIndexAdd
import MathlibExt.NumberTheory.BinomidIndexPeriodicOfMonotone
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The repeated block (0, 1, 0, 2) is not nondecreasing.
private def e (i : ℕ) : ℕ :=
  if i % 2 = 0 then 0 else if i % 4 = 1 then 1 else 2

private theorem sum_e (n : ℕ) : ∑ i ∈ Finset.range n, e i = n / 2 + n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold e
    split_ifs <;> omega

private theorem e_binomid : IsBinomidIndex e := by
  apply (isBinomidIndex_iff_partialSum e).1.mpr
  intro k n _ hkn
  simp only [sum_e]
  omega

private theorem e_period (i : ℕ) : e (i + 4) = e i := by
  have h₂ : (i + 4) % 2 = i % 2 := by omega
  have h₄ : (i + 4) % 4 = i % 4 := by omega
  simp only [e, h₂, h₄]

-- At the sixth entry the split into lengths two and four attains the partial sum.
example : (∑ i ∈ Finset.range 6, e i) = 4 ∧
    (∑ i ∈ Finset.range 2, e i) + (∑ i ∈ Finset.range 4, e i) = 4 := by
  norm_num [sum_e]

-- A binomid competitor with the same first five entries cannot put zero in the sixth.
example (γ : ℕ → ℕ) (hγ : IsBinomidIndex γ) (hagree : ∀ i < 5, γ i = e i) : 1 ≤ γ 5 := by
  let t (n : ℕ) := ∑ i ∈ Finset.range n, γ i
  have hp (n : ℕ) (hn : n ≤ 5) : t n = ∑ i ∈ Finset.range n, e i :=
    Finset.sum_congr rfl fun i hi => hagree i ((Finset.mem_range.mp hi).trans_le hn)
  have hsplit : t 2 + t 4 ≤ t 6 :=
    (isBinomidIndex_iff_partialSum γ).1.mp hγ 4 6 (by decide) (by decide)
  rw [hp 2 (by decide), hp 4 (by decide), show t 6 = t 5 + γ 5 from Finset.sum_range_succ γ 5,
    hp 5 (by decide)] at hsplit
  norm_num [sum_e] at hsplit
  omega

example : IsLexMinimalExtension e :=
  isLexMinimalExtension_of_periodic e_binomid (p := 4) (by decide) e_period

-- This sequence begins with 0, 2 and then has only ones. Its sum relation needs a threshold.
private def g (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 2 else 1

private theorem sum_g (n : ℕ) : ∑ i ∈ Finset.range n, g i = if n < 2 then 0 else n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold g
    split_ifs <;> omega

private theorem g_binomid : IsBinomidIndex g := by
  apply (isBinomidIndex_iff_partialSum g).1.mpr
  intro k n _ hkn
  simp only [sum_g]
  split_ifs <;> omega

-- The split is tight at n = 2, but fails at n = 1.
example : (∑ i ∈ Finset.range 4, g i) = 4 ∧
    (∑ i ∈ Finset.range 2, g i) + (∑ i ∈ Finset.range 2, g i) = 4 ∧
    (∑ i ∈ Finset.range 3, g i) ≠ (∑ i ∈ Finset.range 1, g i) + ∑ i ∈ Finset.range 2, g i := by
  rw [sum_g 4, sum_g 2, sum_g 3, sum_g 1]
  decide

example : IsLexMinimalExtensionOf g 4 :=
  isLexMinimalExtensionOf_of_sum_period g_binomid (p := 2) (N := 2) (by decide) fun n hn => by
    simp only [sum_g]
    split_ifs <;> omega
