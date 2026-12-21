/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.JordanTotient
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Dirichlet series of Jordan's totient

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §3.14.
-/

namespace ArithmeticFunction
open Complex

/-- **Dirichlet series of Jordan's totient.** For $k\ge0$ and $\Re(s)>k+1$, the series with
coefficients $J_k(n)$ converges absolutely to $\zeta(s-k)/\zeta(s)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.14, (3.87), p. 16. -/
public theorem LSeriesHasSum_jordanTotient (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesHasSum (fun n => (jordanTotient k n : ℂ)) s (riemannZeta (s - k) / riemannZeta s) := by
  have h₀ : 1 < s.re := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have h₁ : 1 < (s - k).re := by simpa [sub_re] using (lt_sub_iff_add_lt'.mpr hs)
  have hpow : LSeriesHasSum (fun n : ℕ => (n : ℂ)^k) s (riemannZeta (s-k)) := by
    refine (show HasSum _ _ from LSeriesHasSum_one h₁).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, cpow_sub _ _ (Nat.cast_ne_zero.mpr hn),
        cpow_natCast, one_div, inv_div]
  have hμ : LSeriesHasSum (fun n => (moebius n : ℂ)) s (riemannZeta s)⁻¹ := by
    have h := LSeries_one_mul_Lseries_moebius h₀
    rw [LSeries_one_eq_riemannZeta h₀] at h
    convert (LSeriesSummable_moebius_iff.mpr h₀).LSeriesHasSum using 1
    exact (eq_inv_of_mul_eq_one_right h).symm
  rw [div_eq_mul_inv]
  refine (LSeriesHasSum_congr _ _ (f := LSeries.convolution (fun n : ℕ => (n : ℂ)^k)
    (fun n => (moebius n : ℂ))) ?_).mp (hpow.convolution hμ)
  intro n hn
  rw [LSeries.convolution_def]
  change (∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℂ)^k * (moebius x.2 : ℂ)) = _
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (i : ℂ)^k * moebius j)]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm] using
    congrArg (fun t : ℤ => (t : ℂ)) (jordanTotient_eq_sum_moebius (k := k) hn).symm

/-- **Dirichlet series of Euler's totient.** For $\Re(s)>2$, the series with coefficients
$\varphi(n)$ converges absolutely to $\zeta(s-1)/\zeta(s)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.13.1, (3.76), p. 15. -/
public theorem LSeriesHasSum_totient {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum (fun n => (n.totient : ℂ)) s (riemannZeta (s - 1) / riemannZeta s) := by
  simpa only [jordanTotient_one_apply, Nat.cast_one] using
    LSeriesHasSum_jordanTotient 1 (by norm_num; exact hs)

end ArithmeticFunction
