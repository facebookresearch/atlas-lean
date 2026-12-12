/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasPolynomialDivisorCounts

/-! # Tests for divisor counts in Lucas polynomial quotients -/

open MathlibExt.NumberTheory.SuperFibocatalanWanted

-- At level 2 the denominator contributes twice, but the numerator contributes only once.
example : ¬ ∃ q : MvPolynomial (Fin 2) ℤ,
    q * ([2, 2].map lucasPoly).prod = ([4].map lucasPoly).prod := by
  intro h
  have := countP_dvd_le_of_lucasPoly_prod_quotient [4] [2, 2]
    (by simp) (by simp) h 2 (by decide)
  contradiction

-- An index of 1 contributes no divisibility condition, even against an empty numerator list.
example (d : ℕ) (hd : 2 ≤ d) : [1].countP (fun k : ℕ => d ∣ k) ≤ 0 := by
  exact countP_dvd_le_of_lucasPoly_prod_quotient [] [1] (by simp) (by simp)
    ⟨1, by simp [lucasPoly]⟩ d hd
