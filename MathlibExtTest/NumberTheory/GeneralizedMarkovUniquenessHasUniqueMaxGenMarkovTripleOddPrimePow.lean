/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow
import Mathlib.Tactic.NormNum

/-!
# Tests of prime-power generalized Markov uniqueness

Concrete odd prime-square instances and equality of endpoint sums in the doubled-prime-power
case.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.10.
-/

namespace MathlibExtTest.NumberTheory
namespace GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow

open MetaMathlibExt

example : HasUniqueMaxGenMarkovTriple 3 361 := by
  apply hasUniqueMaxGenMarkovTriple_odd_prime_pow (p := 19) (m := 2)
  · exact ⟨1, 41, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · norm_num
  · omega
  · left; norm_num
  · norm_num

example : HasUniqueMaxGenMarkovTriple 6 1681 := by
  apply hasUniqueMaxGenMarkovTriple_odd_prime_pow (p := 41) (m := 2)
  · exact ⟨1, 113, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · norm_num
  · omega
  · left; norm_num
  · norm_num

example {k p m a c a' c' : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hk : ¬ (p : ℤ) ∣ (k : ℤ) ^ 2 - 4)
    (h : IsGenMarkovTriple k a (2 * p ^ m) c)
    (h' : IsGenMarkovTriple k a' (2 * p ^ m) c')
    (ha : a ≤ 2 * p ^ m) (hc : c ≤ 2 * p ^ m)
    (ha' : a' ≤ 2 * p ^ m) (hc' : c' ≤ 2 * p ^ m) : a + c = a' + c' := by
  obtain ⟨u, v, _, _, _, huniq⟩ := hasUniqueMaxGenMarkovTriple_odd_prime_pow
    ⟨a, c, h⟩ hp hp2 hm (Or.inr rfl) hk
  rcases huniq a c h ha hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases huniq a' c' h' ha' hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow
end MathlibExtTest.NumberTheory
