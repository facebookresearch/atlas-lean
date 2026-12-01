/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.LaurentSeries

/-!
# Frobenius on Laurent series

For a commutative ring `R` of exponential characteristic `p` and `f ∈ R((t))`, the `p`-th power
`f^p` has coefficient `frobenius (f.coeff k)` at `t^{pk}` and `0` at exponents not divisible by
`p` (`LaurentSeries.coeff_pow_expChar`). This extends Mathlib's `PowerSeries.map_frobenius_expand`
from power series to Laurent series, by writing `f = t^{ord f} · g` with `g` a power series.
-/

@[expose] public section

namespace LaurentSeries

/-- **Frobenius on Laurent series.** Let `R` be a commutative ring of exponential characteristic
`p`. For a Laurent series `f ∈ R((t))`, the coefficient of `t^n` in `f^p` is
`frobenius (f.coeff (n / p))` when `p ∣ n`, and `0` otherwise: `f(t)^p = f^{(p)}(t^p)`, with
`f^{(p)}` obtained by raising each coefficient to the `p`-th power. Over `𝔽_p`, `f(t)^p = f(t^p)`.

This is the Laurent-series form of Mathlib's `PowerSeries.map_frobenius_expand`. -/
theorem coeff_pow_expChar {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (f : LaurentSeries R) (n : ℤ) :
    (f ^ p).coeff n = if (p : ℤ) ∣ n then frobenius R p (f.coeff (n / p)) else 0 := by
  have hp0 : p ≠ 0 := expChar_ne_zero R p
  set o := f.order
  set g := f.powerSeriesPart
  have hf : f = HahnSeries.single o 1 * HahnSeries.ofPowerSeries ℤ R g :=
    (single_order_mul_powerSeriesPart f).symm
  have hfp : f ^ p = HahnSeries.single ((p : ℤ) * o) 1 *
      HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.map (frobenius R p) (PowerSeries.expand p hp0 g)) := by
    rw [PowerSeries.map_frobenius_expand, map_pow, ← one_pow p, ← nsmul_eq_mul,
      ← HahnSeries.single_pow, ← mul_pow, ← hf]
  rw [hfp, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  conv_rhs => rw [hf, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  have hpz : (0 : ℤ) < p := by exact_mod_cast expChar_pos R p
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    have hdiv : (p : ℤ) * k / p = k := by rw [Int.mul_ediv_cancel_left _ hpz.ne']
    simp only [dvd_mul_right, ↓reduceIte, hdiv, ← mul_sub]
    by_cases hk : k - o < 0
    · have hk' : (p : ℤ) * (k - o) < 0 := mul_neg_of_pos_of_neg hpz hk
      simp only [hk', hk, ↓reduceIte, map_zero]
    · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
      rw [he]
      have h1 : (p : ℤ) * (e : ℤ) = ((p * e : ℕ) : ℤ) := by push_cast; ring
      have h2 : ¬ ((p * e : ℕ) : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
      have h3 : ¬ ((e : ℕ) : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
      simp only [h1, h2, h3, ↓reduceIte, Int.natAbs_natCast, PowerSeries.coeff_map,
        PowerSeries.coeff_expand, dvd_mul_right, Nat.mul_div_cancel_left _ (expChar_pos R p)]
  · simp only [hn, ↓reduceIte]
    split_ifs with h0
    · rfl
    · have h0' : 0 ≤ n - (p : ℤ) * o := not_lt.mp h0
      have hnd : ¬ p ∣ (n - (p : ℤ) * o).natAbs := fun hd => hn (by
        have : ((n - (p : ℤ) * o).natAbs : ℤ) = n - p * o := Int.natAbs_of_nonneg h0'
        have hd' : (p : ℤ) ∣ n - p * o := by rw [← this]; exact_mod_cast hd
        simpa using dvd_add hd' (dvd_mul_right (p : ℤ) o))
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_expand, hnd, ↓reduceIte, map_zero]

end LaurentSeries
