/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsNaturalExpansionCountEqFibonacciRepresentationCount
import Mathlib.Tactic.LinearCombination

/-!
# Tests for natural expansion counts and Fibonacci representation counts

Concrete Bergman expansions of four, five and eight exercise distinct minimum positions and
the odd and even Fibonacci families.
-/

open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsNaturalExpansionCountEqFibonacciRepresentationCount

open MetaMathlibExt

example : naturalExpansionCount 4 = fibonacciRepresentationCount 12 := by
  have hneg2 : φ ^ (-2 : ℤ) = 2 - φ := by
    have h := basePhiValue_one_neg_two
    rw [basePhiValue, Finset.sum_pair (by decide), zpow_one] at h
    linarith
  have hval : basePhiValue ({2, 0, -2} : Finset ℤ) = ((4 : ℕ) : ℝ) := by
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, zpow_ofNat, zpow_zero, hneg2, Real.goldenRatio_sq]
    ring
  have hS : IsBergmanExpansion ({2, 0, -2} : Finset ℤ) := by
    unfold IsBergmanExpansion
    decide
  have hR : IsLeast (({2, 0, -2} : Finset ℤ) : Set ℤ) (-2) := by
    refine ⟨by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have h := naturalExpansionCount_eq_fibonacciRepresentationCount 4 (by decide) hS hval hR
  norm_num at h
  exact h

example : fibonacciRepresentationCount 40 = 5 := by
  have hneg2 : φ ^ (-2 : ℤ) = 2 - φ := by
    have h := basePhiValue_one_neg_two
    rw [basePhiValue, Finset.sum_pair (by decide), zpow_one] at h
    linarith
  have hneg4 : φ ^ (-4 : ℤ) = 5 - 3 * φ := by
    rw [show (-4 : ℤ) = (-2 : ℤ) * (2 : ℕ) by norm_num, zpow_mul, zpow_natCast, hneg2]
    linear_combination Real.goldenRatio_sq
  have hneg1 : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have hval : basePhiValue ({3, -1, -4} : Finset ℤ) = ((5 : ℕ) : ℝ) := by
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, zpow_ofNat, hneg1, hneg4, pow_succ, Real.goldenRatio_sq]
    linear_combination Real.goldenRatio_sq
  have hS : IsBergmanExpansion ({3, -1, -4} : Finset ℤ) := by
    unfold IsBergmanExpansion
    decide
  have hR : IsLeast (({3, -1, -4} : Finset ℤ) : Set ℤ) (-4) := by
    refine ⟨by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have h := naturalExpansionCount_eq_fibonacciRepresentationCount 5 (by decide) hS hval hR
  have hn := (naturalExpansionCount_fib 1).2
  norm_num at h hn
  exact h.symm.trans hn

example : fibonacciRepresentationCount 64 = 5 := by
  have hneg2 : φ ^ (-2 : ℤ) = 2 - φ := by
    have h := basePhiValue_one_neg_two
    rw [basePhiValue, Finset.sum_pair (by decide), zpow_one] at h
    linarith
  have hneg4 : φ ^ (-4 : ℤ) = 5 - 3 * φ := by
    rw [show (-4 : ℤ) = (-2 : ℤ) * (2 : ℕ) by norm_num, zpow_mul, zpow_natCast, hneg2]
    linear_combination Real.goldenRatio_sq
  have hval : basePhiValue ({4, 0, -4} : Finset ℤ) = ((8 : ℕ) : ℝ) := by
    rw [basePhiValue, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, zpow_zero, hneg4, zpow_ofNat,
      show φ ^ (4 : ℕ) = (φ ^ 2) ^ 2 by ring, Real.goldenRatio_sq]
    linear_combination Real.goldenRatio_sq
  have hS : IsBergmanExpansion ({4, 0, -4} : Finset ℤ) := by
    unfold IsBergmanExpansion
    decide
  have hR : IsLeast (({4, 0, -4} : Finset ℤ) : Set ℤ) (-4) := by
    refine ⟨by decide, ?_⟩
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  have h := naturalExpansionCount_eq_fibonacciRepresentationCount 8 (by decide) hS hval hR
  have hn := (naturalExpansionCount_fib 2).1
  norm_num at h hn
  exact h.symm.trans hn

end MathlibExtTest.NumberTheory.Digits.BasePhiRepresentationsNaturalExpansionCountEqFibonacciRepresentationCount
