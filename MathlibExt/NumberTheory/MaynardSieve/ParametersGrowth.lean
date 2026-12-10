/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Parameters
public import Mathlib.Data.Nat.Totient
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import Mathlib.Tactic

/-!
# Growth of the `W`-trick modulus

For `W = ∏_{p ≤ D₀(N)} p` and `L = (θ/2 - δ) log (N + 3)`, the quantity
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L)` tends to `0` for every
`a`; this is the smallness of the error terms in Maynard's one-dimensional sums relative to the
main term `(φ(W)/W) log R`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 6 (the error terms of Lemma 6.1, with
`D₀ ≍ log log N`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology

private theorem one_add_log_one_add_mul_le {c₀ ℓ : ℝ} (hc : 0 < c₀) (hℓ : 1 ≤ ℓ) :
    1 + Real.log (1 + c₀ * ℓ) ≤ (1 + Real.log (1 + c₀)) * (1 + Real.log ℓ) := by
  have h1 : 1 + c₀ * ℓ ≤ (1 + c₀) * ℓ := by
    have : (1 + c₀) * ℓ = ℓ + c₀ * ℓ := by ring
    linarith
  have h2 : Real.log (1 + c₀ * ℓ) ≤ Real.log (1 + c₀) + Real.log ℓ := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : 0 ≤ Real.log (1 + c₀) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have h5 : 0 ≤ Real.log (1 + c₀) * Real.log ℓ := mul_nonneg h3 h4
  have h6 : (1 + Real.log (1 + c₀)) * (1 + Real.log ℓ) =
      1 + Real.log ℓ + Real.log (1 + c₀) + Real.log (1 + c₀) * Real.log ℓ := by ring
  rw [h6]; linarith

private theorem key_bound {r S G K K' lam ℓ c₀ : ℝ} (a : ℕ) (hr0 : 0 ≤ r)
    (hr : r ≤ Real.exp 200 * (K * lam) ^ 98) (hS0 : 0 ≤ S) (hS : S ≤ 20 * (K * lam))
    (hG0 : 0 ≤ G) (hG : G ≤ K' * lam) (hK : 1 ≤ K) (hlam : 1 ≤ lam) (hℓ : 0 < ℓ)
    (hc : 0 < c₀) :
    r * (1 + S) * G ^ a / (c₀ * ℓ / r) ≤
      Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ * (lam ^ (197 + a) / ℓ) := by
  rcases eq_or_lt_of_le hr0 with hr' | hr'
  · rw [← hr']; simp only [zero_mul, zero_div]
    have : 0 ≤ K' := by
      have := hG0.trans hG
      exact nonneg_of_mul_nonneg_left this (by linarith) |> fun h => by nlinarith
    positivity
  have hK0 : 0 ≤ K * lam := by positivity
  have hK'0 : 0 ≤ K' * lam := hG0.trans hG
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  calc r * (1 + S) * G ^ a * r = r ^ 2 * (1 + S) * G ^ a := by ring
    _ ≤ (Real.exp 200 * (K * lam) ^ 98) ^ 2 * (1 + 20 * (K * lam)) * (K' * lam) ^ a := by
        gcongr
    _ ≤ (Real.exp 200 * (K * lam) ^ 98) ^ 2 * ((1 + 20 * K) * lam) * (K' * lam) ^ a := by
        gcongr
        have : 1 + 20 * (K * lam) ≤ lam + 20 * K * lam := by nlinarith
        linarith [show (1 + 20 * K) * lam = lam + 20 * K * lam by ring]
    _ = Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ * (lam ^ (197 + a) / ℓ) *
          (c₀ * ℓ) := by
        have hℓ0 : ℓ ≠ 0 := hℓ.ne'
        have hc0 : c₀ ≠ 0 := hc.ne'
        rw [show Real.exp 400 = Real.exp 200 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        field_simp
        ring

/-- **The error-to-main ratio of Maynard's one-dimensional sums tends to zero.** For
`W = ∏_{p ≤ D₀(N)} p`, `L = (θ/2 - δ) log (N + 3)` with `θ/2 - δ > 0`, and every `a : ℕ`,
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L) → 0` (Maynard,
*Small gaps between primes*, arXiv:1311.4600v3, Section 6). -/
theorem tendsto_sieve_error_ratio (h₀ : ℕ) {θ δ : ℝ} (hθδ : 0 < θ / 2 - δ) (a : ℕ) :
    Tendsto (fun N : ℕ =>
      ((primorial (sieveD h₀ N) : ℝ) / (primorial (sieveD h₀ N)).totient) *
        (1 + ∑ p ∈ (primorial (sieveD h₀ N)).primeFactors, Real.log p / p) *
          (1 + Real.log (1 + sieveL θ δ N)) ^ a /
        (((primorial (sieveD h₀ N)).totient : ℝ) / primorial (sieveD h₀ N) * sieveL θ δ N))
      atTop (𝓝 0) := by
  set c₀ := θ / 2 - δ with hc₀
  set K : ℝ := 2 + Real.log (4 ^ max h₀ 2 + 1) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ Real.log (4 ^ max h₀ 2 + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 4 ^ max h₀ 2 := one_le_pow₀ (by norm_num)
      linarith)
    rw [hK]; linarith
  set K' : ℝ := 1 + Real.log (1 + c₀) with hK'
  have hK'1 : 1 ≤ K' := by
    have : 0 ≤ Real.log (1 + c₀) := Real.log_nonneg (by linarith)
    rw [hK']; linarith
  set C : ℝ := Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ with hC
  have hlim := (tendsto_one_add_log_pow_div (197 + a)).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_) hlim
  · set W := primorial (sieveD h₀ N)
    have hW : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (primorial_pos _).ne'
    have hL := sieveL_pos hθδ N
    have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
    have hS : 0 ≤ ∑ p ∈ W.primeFactors, Real.log p / p :=
      Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hlog : 0 ≤ 1 + Real.log (1 + sieveL θ δ N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + sieveL θ δ N by linarith); linarith
    positivity
  · have hX := one_add_log_one_add_log_primorial_le h₀ N
    have hW : 1 ≤ primorial (sieveD h₀ N) :=
      Nat.one_le_iff_ne_zero.mpr (primorial_pos _).ne'
    have hℓ := one_le_log_add_three N
    have hL : sieveL θ δ N = c₀ * Real.log ((N : ℝ) + 3) := rfl
    rw [hL]
    generalize primorial (sieveD h₀ N) = W at hX hW ⊢
    generalize Real.log ((N : ℝ) + 3) = ℓ at hX hℓ ⊢
    have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
    have hlam : 1 ≤ 1 + Real.log ℓ := by have := Real.log_nonneg hℓ; linarith
    have hX0 : 0 ≤ 1 + Real.log (1 + Real.log ((W : ℝ) + 1)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((W : ℝ) + 1) by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (W : ℝ) + 1 by linarith); linarith)
      linarith
    have hden : ((W.totient : ℝ) / W * (c₀ * ℓ)) = c₀ * ℓ / ((W : ℝ) / W.totient) := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm (c₀ * ℓ)]
    rw [hden]
    refine key_bound a (by positivity) ((self_div_totient_le hW).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hX 98) (Real.exp_pos _).le))
      (Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      ((sum_primeFactors_log_div_le hW).trans (mul_le_mul_of_nonneg_left hX (by norm_num)))
      ?_ (one_add_log_one_add_mul_le hθδ hℓ) hK1 hlam (by linarith) hθδ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + c₀ * ℓ by nlinarith)
    linarith

end MathlibExt.NumberTheory.MaynardSieve
