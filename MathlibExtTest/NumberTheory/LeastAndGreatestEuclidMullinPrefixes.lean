/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastAndGreatestEuclidMullinPrefixes

open MetaMathlibExt

example : (12603664039 : ℕ) = 23 * 1607 * 340999 :=
  least_and_greatest_euclid_mullin_prefixes.2.2

/-- The shared first step: `1 + 2 = 3` gives `3` under both rules. -/
example : Nat.minFac ((∏ j : Fin 1, (![2, 3, 7, 43, 13, 53, 5] : Fin 7 → ℕ) ⟨j.val, by omega⟩) + 1)
      = 3 ∧
    ((∏ j : Fin 1, (![2, 3, 7, 43, 139, 50207, 340999] : Fin 7 → ℕ) ⟨j.val, by omega⟩) +
      1).primeFactors.sup id = 3 :=
  least_and_greatest_euclid_mullin_prefixes.1 0

/-- The split after `43`: `1807 = 13 · 139` gives `13` under the least-factor rule and `139`
under the greatest-factor rule. -/
example : Nat.minFac ((∏ j : Fin 4, (![2, 3, 7, 43, 13, 53, 5] : Fin 7 → ℕ) ⟨j.val, by omega⟩) + 1)
      = 13 ∧
    ((∏ j : Fin 4, (![2, 3, 7, 43, 139, 50207, 340999] : Fin 7 → ℕ) ⟨j.val, by omega⟩) +
      1).primeFactors.sup id = 139 :=
  least_and_greatest_euclid_mullin_prefixes.1 3

/-- The final choices: `5` under the least-factor rule and `340999` under the greatest-factor
rule. -/
example : Nat.minFac ((∏ j : Fin 6, (![2, 3, 7, 43, 13, 53, 5] : Fin 7 → ℕ) ⟨j.val, by omega⟩) + 1)
      = 5 ∧
    ((∏ j : Fin 6, (![2, 3, 7, 43, 139, 50207, 340999] : Fin 7 → ℕ) ⟨j.val, by omega⟩) +
      1).primeFactors.sup id = 340999 :=
  least_and_greatest_euclid_mullin_prefixes.1 5

example : (251035 : ℕ) = 5 * 50207 :=
  least_and_greatest_euclid_mullin_prefixes.2.1
