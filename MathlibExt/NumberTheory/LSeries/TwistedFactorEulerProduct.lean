/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients
public import MathlibExt.NumberTheory.LSeries.OesterleConditionC1

/-!
# The Euler product of a twisted factor series

For `D ≠ -1` and a completely multiplicative `γ : ℕ →*₀ ℂ` with `|γ(n)| ≤ 1`, the coefficients
`twistedFactorCoeff D γ = |μ| γ √· ⍟ χ_D γ √·` are multiplicative, their local power series at a
prime `p` is `(1 + γ(p)√p X) ∑_k (χ_D(p) γ(p)√p)^k X^k`, and for `Re s > 3/2` their L-series
converges absolutely and is the Euler product
`∏_p (1 + γ(p)√p p^{-s}) / (1 - χ_D(p) γ(p)√p p^{-s})`
(`MetaMathlibExt.twistedFactorCoeff_eulerProduct`).

## Proof

Both factors are multiplicative and bounded by `√n`; the first vanishes at `p^k`, `k ≥ 2`, and the
second is completely multiplicative. The local series of the convolution is the product of the
local series (`LSeries.mk_convolution_prime_pow`), and the Euler
product is Mathlib's `EulerProduct.eulerProduct_hasProd` for the terms of the L-series.

## Main results

* `MetaMathlibExt.twistedFactorCoeff_eulerProduct`.
* `MetaMathlibExt.twistedFactorCoeff_eulerProduct_of_prime`: the same, from `|γ(p)| ≤ 1` at the
  primes.
-/

@[expose] public section

open ArithmeticFunction Complex
open scoped LSeries.notation

namespace MetaMathlibExt

namespace TwistedFactorEulerProduct

open AbsMoebiusKronecker

-- `|χ_D(n)| ≤ 1` in `ℂ` for `n ≠ 0`.
private theorem norm_kroneckerSym_le_one {D : ℤ} (hD : D ≠ -1) {n : ℕ} (hn : n ≠ 0) :
    ‖(kroneckerSym D n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_kroneckerSym_le_one D hD hn

-- The two halves `|μ(n)| γ(n) √n` and `χ(n) γ(n) √n` of `twistedFactorCoeff`.
private noncomputable def half1 (γ : ℕ →*₀ ℂ) (n : ℕ) : ℂ :=
  ((|moebius n| : ℤ) : ℂ) * γ n * (Real.sqrt n : ℂ)

private noncomputable def half2 (D : ℤ) (γ : ℕ →*₀ ℂ) (n : ℕ) : ℂ :=
  (kroneckerSym D n : ℂ) * γ n * (Real.sqrt n : ℂ)

private theorem half1_prime_pow (γ : ℕ →*₀ ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    half1 γ (p ^ k) = if k = 0 then 1 else if k = 1 then γ p * (Real.sqrt p : ℂ) else 0 := by
  unfold half1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [moebius_apply_prime_pow hp hk.ne']
  by_cases h1 : k = 1
  · subst h1; simp
  · simp [h1, hk.ne']

private theorem half2_prime_pow {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) {p : ℕ} (k : ℕ) :
    half2 D γ (p ^ k) = ((kroneckerSym D p : ℂ) * γ p * (Real.sqrt p : ℂ)) ^ k := by
  unfold half2
  have hsqrt : √((p : ℝ) ^ k) = √(p : ℝ) ^ k := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      (Real.rpow_pow_comm (Nat.cast_nonneg p) (1 / 2) k).symm]
  rw [kroneckerSym_pow hD, map_pow, Nat.cast_pow, hsqrt]
  push_cast
  ring

private theorem half1_mul (γ : ℕ →*₀ ℂ) {m n : ℕ} (h : m.Coprime n) :
    half1 γ (m * n) = half1 γ m * half1 γ n := by
  unfold half1
  rw [isMultiplicative_moebius.map_mul_of_coprime h, abs_mul, map_mul, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

private theorem half2_mul {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (m n : ℕ) :
    half2 D γ (m * n) = half2 D γ m * half2 D γ n := by
  unfold half2
  rw [kroneckerSym_mul D hD, map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

private theorem norm_half1_le (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) (n : ℕ) :
    ‖half1 γ n‖ ≤ Real.sqrt n := by
  unfold half1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_intCast, ← Int.cast_abs, abs_abs]
  have hμ : ((|moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have h0 : (0 : ℝ) ≤ ((|moebius n| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg _
  calc ((|moebius n| : ℤ) : ℝ) * ‖γ n‖ * √(n : ℝ) ≤ 1 * 1 * √(n : ℝ) := by
        gcongr; exact hγ n
    _ = √(n : ℝ) := by ring

private theorem norm_half2_le {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (n : ℕ) : ‖half2 D γ n‖ ≤ Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [half2]
  have hχ := norm_kroneckerSym_le_one hD hn
  unfold half2
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖(kroneckerSym D n : ℂ)‖ * ‖γ n‖ * √(n : ℝ) ≤ 1 * 1 * √(n : ℝ) := by
        gcongr
        exact hγ n
    _ = √(n : ℝ) := by ring

-- A function bounded by `√n` has an absolutely convergent L-series for `Re s > 3/2`.
private theorem lseriesSummable_of_le_sqrt {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ Real.sqrt n) {s : ℂ}
    (hs : 3 / 2 < s.re) : LSeriesSummable f s :=
  LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => by
    rw [one_mul, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; exact hf n⟩

-- Mathlib's `EulerProduct.eulerProduct_hasProd` for the terms of the L-series of a multiplicative
-- function, with given local factors.
private theorem hasProd_lseries_of_mul (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) {s : ℂ} (hs : LSeriesSummable f s)
    (F : Nat.Primes → ℂ)
    (hF : ∀ p : Nat.Primes,
      HasSum (fun e => f ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e) (F p)) :
    HasProd F (LSeries f s) := by
  have hterm : ∀ n : ℕ, n ≠ 0 → LSeries.term f s n = f n * (n : ℂ) ^ (-s) := fun n hn => by
    rw [LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv]
  have h1' : LSeries.term f s 1 = 1 := by rw [hterm 1 one_ne_zero, h1]; simp
  have hm : ∀ {m n : ℕ}, m.Coprime n →
      LSeries.term f s (m * n) = LSeries.term f s m * LSeries.term f s n := by
    intro m n h
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [hterm _ (mul_ne_zero hm hn), hterm m hm, hterm n hn, hmul m n h, Nat.cast_mul,
      natCast_mul_natCast_cpow]
    ring
  rw [LSeries]
  refine (EulerProduct.eulerProduct_hasProd h1' hm (summable_norm_iff.2 hs)
    (LSeries.term_zero _ _)).congr_fun fun p => ?_
  symm
  refine HasSum.tsum_eq ((hF p).congr_fun fun e => ?_)
  rw [hterm _ (pow_ne_zero _ p.prop.ne_zero), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

private theorem hasProd_half1 (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => 1 + γ p * (√((p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s))
      (LSeries (half1 γ) s) := by
  refine hasProd_lseries_of_mul _ (by simp [half1]) (fun m n h => half1_mul γ h)
    (lseriesSummable_of_le_sqrt (norm_half1_le γ hγ) hs) _ fun p => ?_
  have hp := p.prop
  have hz : ∀ e ∉ Finset.range 2, half1 γ ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e = 0 := by
    intro e he
    simp only [Finset.mem_range, not_lt] at he
    rw [half1_prime_pow γ hp]
    simp [show e ≠ 0 by omega, show e ≠ 1 by omega]
  have h : HasSum (fun e => half1 γ ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e)
      (∑ e ∈ Finset.range 2, half1 γ ((p : ℕ) ^ e) * (((p : ℕ) : ℂ) ^ (-s)) ^ e) :=
    hasSum_sum_of_ne_finset_zero hz
  convert h using 1
  simp [Finset.sum_range_succ, half1_prime_pow γ hp]

private theorem hasProd_half2 {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) {s : ℂ}
    (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (kroneckerSym D (p : ℕ) : ℂ) *
        (γ p * (√((p : ℕ) : ℝ) : ℂ)) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (LSeries (half2 D γ) s) := by
  refine hasProd_lseries_of_mul _ (by simp [half2, kroneckerSym_one])
    (fun m n _ => half2_mul hD γ m n) (lseriesSummable_of_le_sqrt (norm_half2_le hD γ hγ) hs) _
    fun p => ?_
  have hp := p.prop
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
  have hX : ‖γ p * (√((p : ℕ) : ℝ) : ℂ)‖ ≤ √((p : ℕ) : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hγ p)
  have hχ := norm_kroneckerSym_le_one hD hp.ne_zero
  have hx : ‖(kroneckerSym D (p : ℕ) : ℂ) * (γ p * (√((p : ℕ) : ℝ) : ℂ)) *
      ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc ‖(kroneckerSym D (p : ℕ) : ℂ)‖ * ‖γ p * (√((p : ℕ) : ℝ) : ℂ)‖ * ((p : ℕ) : ℝ) ^ (-s.re)
        ≤ 1 * √((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re) := by gcongr
      _ = ((p : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + -s.re) := by
          rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  refine (hasSum_geometric_of_norm_lt_one hx).congr_fun fun e => ?_
  rw [half2_prime_pow hD γ e, mul_assoc (kroneckerSym D (p : ℕ) : ℂ), ← mul_pow]

private theorem toAF_apply (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : toArithmeticFunction f n = f n := by
  simp [toArithmeticFunction, hn]

private theorem isMultiplicative_toAF (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) :
    (toArithmeticFunction f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [toAF_apply f one_ne_zero, h1], fun {m n} hm hn hmn => ?_⟩
  rw [toAF_apply f (mul_ne_zero hm hn), toAF_apply f hm, toAF_apply f hn, hmul m n hmn]

end TwistedFactorEulerProduct

open TwistedFactorEulerProduct

/-- **The Euler product of a twisted factor series.** Let `D ≠ -1`, `χ_D(n) = (D/n)` the
Kronecker symbol, and `γ : ℕ →*₀ ℂ` completely multiplicative with `|γ(n)| ≤ 1` for every `n`.
Then the coefficients `twistedFactorCoeff D γ = |μ| γ √· ⍟ χ_D γ √·`:
* are multiplicative;
* have the local power series `(1 + γ(p)√p X) ∑_k (χ_D(p) γ(p)√p)^k X^k` at every prime `p`;
* for `Re s > 3/2`, have an absolutely convergent L-series, equal to the Euler product
  `∏_p (1 + γ(p)√p p^{-s}) (1 - χ_D(p) γ(p)√p p^{-s})⁻¹`.

Source: the Euler product in condition (C2) of J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3
(p. 314), for the `G = L(f ⊗ χ, s)/L(f ⊗ λ, s)` of §4.1 (p. 319). -/
theorem twistedFactorCoeff_eulerProduct {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ)
    (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    (toArithmeticFunction (twistedFactorCoeff D γ)).IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → PowerSeries.mk (fun k => twistedFactorCoeff D γ (p ^ k)) =
      (1 + PowerSeries.C (γ p * (√(p : ℝ) : ℂ)) * PowerSeries.X) *
        PowerSeries.mk (fun k => ((kroneckerSym D p : ℂ) * (γ p * (√(p : ℝ) : ℂ))) ^ k)) ∧
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (twistedFactorCoeff D γ) s ∧
      HasProd (fun p : Nat.Primes => (1 + γ p * (√((p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) *
        (1 - (kroneckerSym D (p : ℕ) : ℂ) * (γ p * (√((p : ℕ) : ℝ) : ℂ)) *
          ((p : ℕ) : ℂ) ^ (-s))⁻¹) (LSeries (twistedFactorCoeff D γ) s) := by
  have hconv : twistedFactorCoeff D γ = half1 γ ⍟ half2 D γ := rfl
  refine ⟨?_, fun p hp => ?_, fun s hs => ?_⟩
  · rw [hconv]
    change (toArithmeticFunction
      ⇑(toArithmeticFunction (half1 γ) * toArithmeticFunction (half2 D γ))).IsMultiplicative
    rw [ArithmeticFunction.toArithmeticFunction_eq_self]
    exact (isMultiplicative_toAF _ (by simp [half1]) (fun m n h => half1_mul γ h)).mul
      (isMultiplicative_toAF _ (by simp [half2, kroneckerSym_one])
        (fun m n _ => half2_mul hD γ m n))
  · rw [hconv, LSeries.mk_convolution_prime_pow _ _ hp]
    congr 1
    · ext k
      rcases k with _ | _ | k
      · simp [half1_prime_pow γ hp]
      · simp [half1_prime_pow γ hp]
      · simp [half1_prime_pow γ hp]
    · ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, half2_prime_pow hD γ k,
        mul_assoc (kroneckerSym D p : ℂ)]
  · have hs1 := lseriesSummable_of_le_sqrt (norm_half1_le γ hγ) hs
    have hs2 := lseriesSummable_of_le_sqrt (norm_half2_le hD γ hγ) hs
    refine ⟨by rw [hconv]; exact hs1.convolution hs2, ?_⟩
    rw [hconv, LSeries_convolution' hs1 hs2]
    exact (hasProd_half1 γ hγ hs).mul (hasProd_half2 hD γ hγ hs)

/-- **The Euler product of a twisted factor series, from bounds at primes.** Let `D ≠ -1`,
`χ_D(n) = (D/n)` the Kronecker symbol, and `γ : ℕ →*₀ ℂ` completely multiplicative with
`|γ(p)| ≤ 1` at every prime `p`. Then the coefficients
`twistedFactorCoeff D γ = |μ| γ √· ⍟ χ_D γ √·`:
* are multiplicative;
* have the local power series `(1 + γ(p)√p X) ∑_k (χ_D(p) γ(p)√p)^k X^k` at every prime `p`;
* for `Re s > 3/2`, have an absolutely convergent L-series, equal to the Euler product
  `∏_p (1 + γ(p)√p p^{-s}) (1 - χ_D(p) γ(p)√p p^{-s})⁻¹`. -/
theorem twistedFactorCoeff_eulerProduct_of_prime {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ)
    (hγ : ∀ p : ℕ, p.Prime → ‖γ p‖ ≤ 1) :
    (toArithmeticFunction (twistedFactorCoeff D γ)).IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → PowerSeries.mk (fun k => twistedFactorCoeff D γ (p ^ k)) =
      (1 + PowerSeries.C (γ p * (√(p : ℝ) : ℂ)) * PowerSeries.X) *
        PowerSeries.mk (fun k => ((kroneckerSym D p : ℂ) * (γ p * (√(p : ℝ) : ℂ))) ^ k)) ∧
    ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (twistedFactorCoeff D γ) s ∧
      HasProd (fun p : Nat.Primes => (1 + γ p * (√((p : ℕ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) *
        (1 - (kroneckerSym D (p : ℕ) : ℂ) * (γ p * (√((p : ℕ) : ℝ) : ℂ)) *
          ((p : ℕ) : ℂ) ^ (-s))⁻¹) (LSeries (twistedFactorCoeff D γ) s) := by
  -- Complete multiplicativity extends the bound at primes to every `n`: `|γ(0)| = 0`,
  -- `|γ(1)| = 1` and `|γ(ab)| = |γ(a)| |γ(b)|`.
  refine twistedFactorCoeff_eulerProduct hD γ fun n => ?_
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact hγ p hp
  | mul a b ha hb =>
    rw [map_mul, norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans (by norm_num)

end MetaMathlibExt
