/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCbar

/-!
# Tests for the binomial congruence with `Cbar`

A corollary for natural upper indices `n ≤ m` exercises exact equality when
`choose n (m + 1)` vanishes. With prime `5`, truncation order `3`, and upper
index `-3`, the interior correction is nonempty and includes a guarded term
with `i > k`. The remainder is nonzero, and `choose (-3) 4 = 15` contributes
one additional power of `5` to its valuation.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Lemma 4
(`integers-2026-A32-lem-4`).
-/

namespace MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCbar

open MetaMathlibExt

example (p m k n : ℕ) (hp : p.Prime) (hmp : m + 1 < p) (hn : n ≤ m) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let C00 : ℚ :=
      (C ((m : ℤ) - k) m + C ((k : ℤ) + m - n) m +
        (-1) ^ (m + 1) * C ((n : ℤ) - 1) m - 1) * C n k
    let Cbar : ℕ → ℕ → ℚ := fun j i =>
      C n j * C ((m : ℤ) - n) (m - j) *
        (if i ≤ k then C ((n : ℤ) - j) (k - i) else 0)
    C ((n : ℤ) * p) (k * p) - C n k =
      C00 + ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Ico 1 j,
        Cbar j i * C ((j * p : ℕ) : ℤ) (i * p) := by
  intro C C00 Cbar
  have h := ringChoose_mul_prime_sub_congr_cbar p m k n hp hmp
  have hz : C n (m + 1) = 0 := by
    simp only [C, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1), Nat.cast_zero, Int.cast_zero]
  exact sub_eq_zero.mp (h.resolve_right (fun h' => h'.1 hz))

example : 5 ≤ padicValRat 5 (9375 : ℚ) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := ringChoose_mul_prime_sub_congr_cbar 5 3 1 (-3) (by decide) (by decide)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hIco1 : Finset.Ico 1 1 = (∅ : Finset ℕ) := by decide
  have hIco2 : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  have hIco3 : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  norm_num [hIcc, hIco1, hIco2, hIco3, Ring.choose_zero_right, Ring.choose_one_right,
    show Ring.choose (2 : ℤ) 3 = 0 by decide,
    show Ring.choose (7 : ℤ) 3 = 35 by decide,
    show Ring.choose (-4 : ℤ) 3 = -20 by decide,
    show Ring.choose (-3 : ℤ) 2 = 6 by decide,
    show Ring.choose (-3 : ℤ) 3 = -10 by decide,
    show Ring.choose (-3 : ℤ) 4 = 15 by decide,
    show Ring.choose (6 : ℤ) 1 = 6 by decide,
    show Ring.choose (-15 : ℤ) 5 = -11628 by decide,
    show Ring.choose (10 : ℤ) 5 = 252 by decide,
    show Ring.choose (15 : ℤ) 5 = 3003 by decide] at h
  have h3 : padicValRat 5 (3 : ℚ) = 0 := by
    change padicValRat 5 ((3 : ℤ) : ℚ) = 0
    rw [padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬ (5 : ℤ) ∣ 3), Nat.cast_zero]
  have h5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by decide)
  have h15 : padicValRat 5 (15 : ℚ) = 1 := by
    rw [show (15 : ℚ) = 5 * 3 by norm_num,
      padicValRat.mul (by norm_num : (5 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0),
      h5, h3, add_zero]
  simpa [h15] using h

end MathlibExtTest.NumberTheory.WolstenholmeBinomialExtensionRingChooseMulPrimeSubCongrCbar
