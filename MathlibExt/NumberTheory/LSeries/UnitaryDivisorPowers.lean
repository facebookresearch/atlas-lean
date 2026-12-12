/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import MathlibExt.NumberTheory.UnitaryDivisorCount
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Dirichlet series for unitary divisor powers

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §4.2.3.
-/

namespace MetaMathlibExt
open Complex Finset ArithmeticFunction

private def U (k : ℕ) := unitaryConv (ArithmeticFunction.pow k) ArithmeticFunction.zeta

private lemma Ueq (k n : ℕ) : U k n = ∑ d ∈ n.unitaryDivisors, d ^ k := by
  rw [U, unitaryConv_apply]; apply sum_congr rfl; intro d hd
  have hn := (Nat.mem_unitaryDivisors.mp hd).2.1
  have hdn := Nat.dvd_of_mem_unitaryDivisors hd
  have hd₀ := ne_zero_of_dvd_ne_zero hn hdn
  have hc := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (Nat.pos_of_ne_zero hd₀)
  simp [ArithmeticFunction.pow_apply, hd₀, hc.ne']

private lemma U_mult (k : ℕ) : (U k).IsMultiplicative :=
  isMultiplicative_unitaryConv isMultiplicative_pow isMultiplicative_zeta

private lemma Ulocal (k : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    U k (p ^ (e+1)) = 1 + (p ^ (e+1)) ^ k := by
  rw [Ueq, Nat.unitaryDivisors_prime_pow hp, sum_pair (Nat.one_lt_pow (by omega) hp.one_lt).ne]
  simp

private lemma unitary_summable (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n => (U k n : ℂ)) s := by
  have hs₁ : 1 < s.re := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hshift : 1 < (s - k).re := by simpa [sub_re] using (lt_sub_iff_add_lt'.mpr hs)
  have hw : LSeriesSummable (fun n : ℕ => (n : ℂ)^k) s := by
    refine (LSeriesSummable_one_iff.mpr hshift).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · simp [hn, cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
  let G := LSeries.convolution (fun n : ℕ => (n : ℂ)^k) 1
  have hG : LSeriesSummable G s := hw.convolution (LSeriesSummable_one_iff.mpr hs₁)
  apply hG.norm.of_norm_bounded
  intro n
  apply LSeries.norm_term_le
  have he : G n = (∑ d ∈ n.divisors, d^k : ℕ) := by
    simp only [G, LSeries.convolution_def, Pi.one_apply, mul_one, Nat.cast_sum, Nat.cast_pow]
    exact Nat.sum_divisorsAntidiagonal (fun d _ => (d : ℂ)^k)
  rw [he, norm_natCast, norm_natCast, Ueq]
  exact_mod_cast sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private lemma norm_prime_term {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    ‖((p : ℕ) : ℂ)^(-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)

/-- **Dirichlet series of unitary divisor powers.** Let $k$ be a nonnegative integer.
For complex $s$ with $\Re(s)>k+1$, the Dirichlet series with coefficients
$\sum_{d\parallel n}d^k$ converges absolutely to $\zeta(s)\zeta(s-k)/\zeta(2s-k)$.
Here $d\parallel n$ means that $d$ divides $n$ and is coprime to $n/d$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2),
§4.2.3, (4.14)–(4.17), p. 20 (states the identity of Dirichlet generating functions; the
half-plane of absolute convergence is proved here). -/
public theorem LSeriesHasSum_unitaryDivisorPow (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => ∑ d ∈ n.unitaryDivisors, (d : ℂ) ^ k) s
      (riemannZeta s * riemannZeta (s - k) / riemannZeta (2 * s - k)) := by
  have h₀ : 1 < s.re := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have h₁ : 1 < (s-k).re := by simpa [sub_re] using (lt_sub_iff_add_lt'.mpr hs)
  have h₂ : 1 < (2*s-k).re := by simp [two_mul, sub_re, add_re]; linarith
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re h₀)
  let f (n : ℕ) : ℂ := U k n
  have ht (n : ℕ) : LSeries.term f s n = f n * z n := by
    simp [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h₀), z, riemannZetaSummandHom,
      div_eq_mul_inv, cpow_neg]
  have he := EulerProduct.eulerProduct_hasProd (f := LSeries.term f s)
    (show LSeries.term f s 1 = 1 by simp [f, (U_mult k).map_one])
    (fun {a b} h => by
      simp only [ht, f, (U_mult k).map_mul_of_coprime h, map_mul, Nat.cast_mul]; ring)
    (summable_norm_iff.mpr (unitary_summable k hs)) (LSeries.term_zero _ _)
  refine (LSeriesHasSum_congr _ _ (f := f) (fun {n} _ => by simp [f, Ueq])).mp
    (LSeriesHasSum_iff.mpr ⟨unitary_summable k hs, ?_⟩)
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h₂)).mpr
  apply (he.mul (riemannZeta_eulerProduct_hasProd h₂)).unique
  apply ((riemannZeta_eulerProduct_hasProd h₀).mul (riemannZeta_eulerProduct_hasProd h₁)).congr_fun
  intro p
  let x := z p
  let y := ((p : ℕ) : ℂ) ^ (-(s-k))
  have hx := norm_prime_term h₀ p
  have hy := norm_prime_term h₁ p
  have hxy := norm_prime_term h₂ p
  have hpos : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hyrep : y = ((p : ℕ) : ℂ)^k * x := by
    change ((p : ℕ) : ℂ) ^ (-(s-k)) = ((p : ℕ) : ℂ)^k * ((p : ℕ) : ℂ) ^ (-s)
    rw [show -(s-(k : ℂ)) = k + -s by ring, cpow_add _ _ hpos, cpow_natCast]
  have hxyrep : ((p : ℕ) : ℂ) ^ (-(2*s-k)) = x*y := by
    change _ = ((p : ℕ) : ℂ) ^ (-s) * ((p : ℕ) : ℂ) ^ (-(s-k))
    rw [← cpow_add _ _ hpos]; congr 1; ring
  change ‖x‖ < 1 at hx
  change ‖y‖ < 1 at hy
  rw [hxyrep] at hxy
  have hlocal : (∑' e : ℕ, LSeries.term f s ((p : ℕ)^e)) =
      1 + x * (1-x)⁻¹ + y * (1-y)⁻¹ := by
    have H := ((hasSum_geometric_of_norm_lt_one hx).mul_left x).add
      ((hasSum_geometric_of_norm_lt_one hy).mul_left y)
    have HH := (hasSum_nat_add_iff (f := fun e => LSeries.term f s ((p : ℕ)^e)) 1).mp
      (H.congr_fun fun e => by
        simp only [ht, f, Ulocal k p.prop, Nat.cast_add, Nat.cast_one, Nat.cast_pow, map_pow,
          hyrep, mul_pow]; change _ = x * x^e + _; ring)
    simpa [f, (U_mult k).map_one, add_comm, add_assoc, add_left_comm] using HH.tsum_eq
  simp only [hlocal, hxyrep]
  change _ * (1-x*y)⁻¹ = (1-x)⁻¹ * (1-y)⁻¹
  have hn {w : ℂ} (hw : ‖w‖ < 1) : 1-w ≠ 0 := fun h => by simp [← sub_eq_zero.mp h] at hw
  field_simp [hn hx, hn hy, hn hxy]; ring

/-- **Dirichlet series of two to the number of distinct prime factors.** For $\Re(s)>1$, the
series with coefficients $2^{\omega(n)}$ converges absolutely to $\zeta(s)^2/\zeta(2s)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2),
§4.2.3, (4.17) at $k=0$ and Remark 42, pp. 20–21 (states the identity for the number of unitary
divisors of $n$; that this number is $2^{\omega(n)}$, and the half-plane of absolute convergence,
are proved here). -/
public theorem LSeriesHasSum_two_pow_omega {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (2 : ℂ) ^ n.primeFactors.card) s
      (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
  have H := LSeriesHasSum_unitaryDivisorPow 0 (s := s) (by simpa using hs)
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, Nat.cast_zero, sub_zero, ← sq] at H
  refine (LSeriesHasSum_congr _ _ ?_).mp H
  intro n hn
  exact_mod_cast card_unitaryDivisors n hn

end MetaMathlibExt
