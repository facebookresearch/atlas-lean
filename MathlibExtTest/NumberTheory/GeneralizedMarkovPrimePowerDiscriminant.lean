/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovPrimePowerDiscriminant

open MetaMathlibExt

-- Only this bridge uses the exposed definitions; its inputs are checked by arithmetic.
private theorem markovNumber_of_checked_triple {k a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + k * (b * c + c * a + a * b) = (3 + 3 * k) * a * b * c) :
    IsGenMarkovNumber k b := by
  unfold IsGenMarkovNumber
  refine ⟨a, c, ?_⟩
  unfold IsGenMarkovTriple
  exact ⟨ha, hb, hc, h⟩

-- The triple (1, 361, 41) is obtained from (1, 5, 41) by replacing 5. Check it directly.
private theorem odd_case : IsGenMarkovNumber 3 361 :=
  markovNumber_of_checked_triple (a := 1) (c := 41) (by decide) (by decide) (by decide) (by decide)

private theorem even_case : IsGenMarkovNumber 6 1681 :=
  markovNumber_of_checked_triple (a := 1) (c := 113) (by decide) (by decide) (by decide) (by decide)

-- The discriminants are 5 and 32, and the two pairs of forbidden factors are (5, 1) and (4, 2).
example : IsGenMarkovNumber 3 361 ∧ (361 : ℕ) = 19 ^ 2 ∧
    ¬ (19 : ℤ) ^ 2 ∣ 3 + 2 ∧ ¬ (19 : ℤ) ^ 2 ∣ 3 - 2 ∧ ¬ (19 : ℤ) ∣ 3 ^ 2 - 4 :=
  ⟨odd_case, by decide, by decide, by decide, by decide⟩

example : IsGenMarkovNumber 6 1681 ∧ (1681 : ℕ) = 41 ^ 2 ∧
    ¬ (41 : ℕ) ^ 2 ∣ 6 / 2 + 1 ∧ ¬ (41 : ℕ) ^ 2 ∣ 6 / 2 - 1 ∧ ¬ (41 : ℤ) ∣ 6 ^ 2 - 4 :=
  ⟨even_case, by decide, by decide, by decide, by decide⟩

-- Without a Markov-number witness, the printed divisibility criterion has a counterexample.
example : (4 : ℕ) ≤ 4 ∧ ¬ (3 : ℕ) ^ 2 ∣ 4 / 2 + 1 ∧ ¬ (3 : ℕ) ^ 2 ∣ 4 / 2 - 1 ∧
    (3 : ℤ) ∣ 4 ^ 2 - 4 := by decide

example : ¬ (19 : ℤ) ∣ 3 ^ 2 - 4 :=
  not_dvd_sq_sub_four_of_genMarkovNumber_prime_pow (m := 2) (by decide) (by decide) (by decide)
    odd_case (Or.inl (by decide)) (Or.inr ⟨⟨1, by decide⟩, by decide, by decide⟩)

example : ¬ (41 : ℤ) ∣ 6 ^ 2 - 4 :=
  not_dvd_sq_sub_four_of_genMarkovNumber_prime_pow (m := 2) (by decide) (by decide) (by decide)
    even_case (Or.inl (by decide)) (Or.inl ⟨by decide, ⟨3, by decide⟩, by decide, by decide⟩)
