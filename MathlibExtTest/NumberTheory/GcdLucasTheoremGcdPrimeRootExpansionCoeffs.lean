/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdLucasTheoremGcdPrimeRootExpansionCoeffs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Irrational

/-!
# Tests for gcds of prime radical-expansion coefficients

Use cubic roots of `3`, `2`, and `17` to exercise the three divisibility cases.
-/

namespace MathlibExtTest.NumberTheory.GcdLucasTheoremGcdPrimeRootExpansionCoeffs

private def coords (v : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => ((coords v n).1 + v * (coords v n).2.2,
      (coords v n).1 + (coords v n).2.1, (coords v n).2.1 + (coords v n).2.2)

private def coeffs (v n : ℕ) : Fin 3 → ℤ :=
  ![(coords v n).1, (coords v n).2.1, (coords v n).2.2]

private theorem expansion (v n : ℕ) (_hn : 1 ≤ n) :
    (((1 : ℕ) : ℝ) + (v : ℝ) ^ (1 / ((3 : ℕ) : ℝ))) ^ n =
      ∑ i : Fin 3, (coeffs v n i : ℝ) * ((v : ℝ) ^ (1 / ((3 : ℕ) : ℝ))) ^ (i : ℕ) := by
  let θ := (v : ℝ) ^ (1 / ((3 : ℕ) : ℝ))
  have hc : θ ^ 3 = v := by
    simpa only [θ, one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg v) (by decide : 3 ≠ 0)
  have he (k : ℕ) : (1 + θ) ^ k =
      (coords v k).1 + (coords v k).2.1 * θ + (coords v k).2.2 * θ ^ 2 := by
    induction k with
    | zero => simp [coords]
    | succ k ih =>
      rw [pow_succ, ih, coords]
      push_cast
      linear_combination ((coords v k).2.2 : ℝ) * hc
  simpa [coeffs, Fin.sum_univ_succ, θ, add_assoc] using he n

example : Finset.univ.gcd (coeffs 3 4) = 1 := by
  have h := MetaMathlibExt.gcd_prime_root_expansion_coeffs (p := 3) (u := 1) (v := 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (coeffs 3) (expansion 3)
  exact h.1 (by norm_num) 4 (by norm_num)

example : Finset.univ.gcd (coeffs 2 6) = 9 := by
  have h := MetaMathlibExt.gcd_prime_root_expansion_coeffs (p := 3) (u := 1) (v := 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (coeffs 2) (expansion 2)
  simpa only [Nat.cast_ofNat, show 2 * 3 + 0 = 6 by decide, show (3 : ℤ) ^ 2 = 9 by decide] using
    h.2.1 1 (by norm_num) (by norm_num) 2 0 (by norm_num) (by norm_num)

example : Finset.univ.gcd (coeffs 17 5) = 9 := by
  have h := MetaMathlibExt.gcd_prime_root_expansion_coeffs (p := 3) (u := 1) (v := 17)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (coeffs 17) (expansion 17)
  simpa only [Nat.cast_ofNat, show 2 * (3 - 1) + 1 = 5 by decide,
    show (3 : ℤ) ^ 2 = 9 by decide] using
    h.2.2 (by norm_num) 2 1 (by norm_num) (by norm_num)

example : Finset.univ.gcd (coeffs 17 6) = 9 := by
  have h := MetaMathlibExt.gcd_prime_root_expansion_coeffs (p := 3) (u := 1) (v := 17)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (coeffs 17) (expansion 17)
  simpa only [Nat.cast_ofNat, show 2 * (3 - 1) + 2 = 6 by decide,
    show (3 : ℤ) ^ 2 = 9 by decide] using
    h.2.2 (by norm_num) 2 2 (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.GcdLucasTheoremGcdPrimeRootExpansionCoeffs
