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
`f^p` has coefficient `frobenius (f.coeff k)` at `t^{pk}` and `0` at exponents prime to `p`
(`LaurentSeries.coeff_pow_expChar`). This extends Mathlib's `PowerSeries.map_frobenius_expand` from
power series to Laurent series, by writing `f = t^{ord f} · g` with `g` a power series.
-/

@[expose] public section

namespace LaurentSeries

/-- Coefficients of a power series viewed as a Laurent series: zero at negative exponents. -/
private theorem coeff_ofPowerSeries {R : Type*} [CommRing R] (g : PowerSeries R) (k : ℤ) :
    (HahnSeries.ofPowerSeries ℤ R g).coeff k =
      if 0 ≤ k then PowerSeries.coeff k.toNat g else 0 := by
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp only [Nat.castOrderEmbedding_apply] at hm
    omega

/-- **Frobenius on Laurent series.** Let `R` be a commutative ring of exponential characteristic
`p`, a prime. For a Laurent series `f ∈ R((t))`, the coefficient of `t^n` in `f^p` is
`frobenius (f.coeff (n / p))` when `p ∣ n`, and `0` otherwise: `f(t)^p = f^{(p)}(t^p)`, with
`f^{(p)}` obtained by raising each coefficient to the `p`-th power. Over `𝔽_p`, `f(t)^p = f(t^p)`.

This is the Laurent-series form of Mathlib's `PowerSeries.map_frobenius_expand`. -/
theorem coeff_pow_expChar {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [ExpChar R p]
    (f : LaurentSeries R) (n : ℤ) :
    (f ^ p).coeff n = if (p : ℤ) ∣ n then frobenius R p (f.coeff (n / p)) else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  set o := f.order
  set g := f.powerSeriesPart
  have hf : f = HahnSeries.single o 1 * HahnSeries.ofPowerSeries ℤ R g :=
    (single_order_mul_powerSeriesPart f).symm
  have hfp : f ^ p = HahnSeries.single ((p : ℤ) * o) 1 *
      HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.map (frobenius R p) (PowerSeries.expand p hp0 g)) := by
    rw [PowerSeries.map_frobenius_expand, map_pow, ← one_pow p, ← nsmul_eq_mul,
      ← HahnSeries.single_pow, ← mul_pow, ← hf]
  have key : ∀ (h : PowerSeries R) (c : ℤ) (n : ℤ),
      (HahnSeries.single c (1 : R) * HahnSeries.ofPowerSeries ℤ R h).coeff n =
        (HahnSeries.ofPowerSeries ℤ R h).coeff (n - c) := by
    intro h c n
    have := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := HahnSeries.ofPowerSeries ℤ R h)
      (a := n - c) (b := c)
    rw [sub_add_cancel, one_mul] at this
    exact this
  rw [hfp, key, coeff_ofPowerSeries]
  conv_rhs => rw [hf, key, coeff_ofPowerSeries]
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    have hdiv : (p : ℤ) * k / p = k := by rw [Int.mul_ediv_cancel_left _ hpz.ne']
    simp only [dvd_mul_right, ↓reduceIte, hdiv, ← mul_sub]
    by_cases hk : 0 ≤ k - o
    · obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hk
      rw [he]
      have h1 : (p : ℤ) * (e : ℤ) = ((p * e : ℕ) : ℤ) := by push_cast; ring
      simp only [h1, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, PowerSeries.coeff_map,
        PowerSeries.coeff_expand, dvd_mul_right, Nat.mul_div_cancel_left _ hp.out.pos]
    · have hk' : ¬ 0 ≤ (p : ℤ) * (k - o) := by
        intro h; exact hk (nonneg_of_mul_nonneg_right (by linarith) hpz)
      simp only [hk', hk, ↓reduceIte, map_zero]
  · simp only [hn, ↓reduceIte]
    split_ifs with h0
    · have hnd : ¬ p ∣ (n - (p : ℤ) * o).toNat := fun hd => hn (by
        have : ((n - (p : ℤ) * o).toNat : ℤ) = n - p * o := Int.toNat_of_nonneg h0
        have hd' : (p : ℤ) ∣ n - p * o := by rw [← this]; exact_mod_cast hd
        simpa using dvd_add hd' (dvd_mul_right (p : ℤ) o))
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_expand, hnd, ↓reduceIte, map_zero]
    · rfl

end LaurentSeries
