/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ValuationOnePointsUnivariate
import Mathlib.Tactic.NormNum

/-!
# Tests for univariate polynomial roots modulo a prime square

Modulo nine, the roots of $X^2 - 1$ among the nine representatives are $1$ and $8$.
The nonzero constant $2$ has no roots modulo nine.
-/

namespace MetaMathlibExt

open Polynomial

example :
    ((Finset.range (3 ^ 2)).filter fun x : ℕ =>
      (3 : ℤ) ^ 2 ∣ (X ^ 2 - C 1 : Polynomial ℤ).eval x).card = 2 ∧
    (X ^ 2 - C 1 : Polynomial ℤ).natDegree = 2 := by
  constructor
  · have h : ((Finset.range 9).filter fun x : ℕ => (9 : ℤ) ∣ (x : ℤ) ^ 2 - 1) = {1, 8} :=
      by decide
    have hc := congrArg Finset.card h
    simpa using hc
  · exact natDegree_X_pow_sub_C 1

example :
    ((Finset.range (3 ^ 2)).filter fun x : ℕ => (3 : ℤ) ^ 2 ∣ (C 2 : Polynomial ℤ).eval x).card = 0 ∧
    (C 2 : Polynomial ℤ).natDegree = 0 := by
  norm_num

example : ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    ((Finset.range (p ^ 2)).filter fun x : ℕ =>
      (p : ℤ) ^ 2 ∣ (C 2 : Polynomial ℤ).eval x).card = 0 := by
  have hdisc : (C (2 : ℤ)).discr ≠ 0 := by rw [discr_C]; exact one_ne_zero
  obtain ⟨P, hP⟩ := card_padicVal_gt_one_le_natDegree (C 2) (by norm_num) hdisc
  exact ⟨P, fun p hp h => Nat.le_zero.mp (by simpa using hP p hp h)⟩

end MetaMathlibExt
