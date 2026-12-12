/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.DedekindPsi
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Dirichlet series of Dedekind's psi function

## References

* R. J. Mathar, *Survey of Dirichlet series of multiplicative arithmetic functions*, §3.14.2.
-/

namespace ArithmeticFunction
open Complex Finset

private lemma psi_le_sigma (n : ℕ) : dedekindPsi n ≤ sigma 1 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [dedekindPsi_one]
  | prime_pow p e hp he =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [dedekindPsi_prime_pow hp (by omega), sigma_one_apply_prime_pow hp, sum_range_succ,
      Nat.succ_sub_one, mul_add, mul_one, ← pow_succ]
    have hle := single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self e))
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_right hle _)
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_dedekindPsi.map_mul_of_coprime hab,
      isMultiplicative_sigma.map_mul_of_coprime hab]
    exact Nat.mul_le_mul ha hb

private lemma psi_summable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (dedekindPsi n : ℂ)) s := by
  have h₀ : 1 < s.re := by linarith
  have h₁ : 1 < (s - 1).re := by simp [sub_re]; linarith
  have hId : LSeriesSummable (fun n : ℕ => (n : ℂ)) s := by
    refine (LSeriesSummable_one_iff.mpr h₁).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · simp [hn, cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
  apply (hId.convolution (LSeriesSummable_one_iff.mpr h₀)).norm.of_norm_bounded
  intro n
  apply LSeries.norm_term_le
  have h : LSeries.convolution (fun n : ℕ => (n : ℂ)) 1 n = (sigma 1 n : ℂ) := by
    simp only [LSeries.convolution_def, Pi.one_apply, mul_one, sigma_one_apply, Nat.cast_sum]
    exact Nat.sum_divisorsAntidiagonal (fun d _ => (d : ℂ))
  rw [h, norm_natCast, norm_natCast]; exact_mod_cast psi_le_sigma n

/-- **Dirichlet series of Dedekind's psi function.** For $\Re(s)>2$, the Dirichlet series
with coefficients $\psi(n)$ converges absolutely to $\zeta(s)\zeta(s-1)/\zeta(2s)$.

Source: R. J. Mathar, [*Survey of Dirichlet series of multiplicative arithmetic functions*](https://arxiv.org/pdf/1106.4038v2), §3.14.2, (3.89), p. 17. -/
public theorem LSeriesHasSum_dedekindPsi {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum (fun n => (dedekindPsi n : ℂ)) s
      (riemannZeta s * riemannZeta (s - 1) / riemannZeta (2 * s)) := by
  have hs₀ : 1 < s.re := by linarith
  have hs₁ : 1 < (s-1).re := by simp [sub_re]; linarith
  have hs₂ : 1 < (2*s).re := by rw [two_mul, add_re]; linarith
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re hs₀)
  let f (n : ℕ) : ℂ := dedekindPsi n
  have ht (n : ℕ) : LSeries.term f s n = f n * z n := by
    simp [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs₀), z, riemannZetaSummandHom,
      div_eq_mul_inv, cpow_neg]
  have H := EulerProduct.eulerProduct_hasProd (f := LSeries.term f s)
    (show LSeries.term f s 1 = 1 by simp [f, dedekindPsi_one]) (fun {m n} h => by
      simp only [ht, f, isMultiplicative_dedekindPsi.map_mul_of_coprime h, map_mul, Nat.cast_mul]
      ring) (summable_norm_iff.mpr (psi_summable hs)) (LSeries.term_zero _ _)
  refine LSeriesHasSum_iff.mpr ⟨psi_summable hs,
    (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs₂)).mpr ?_⟩
  apply (H.mul (riemannZeta_eulerProduct_hasProd hs₂)).unique
  apply ((riemannZeta_eulerProduct_hasProd hs₀).mul
    (riemannZeta_eulerProduct_hasProd hs₁)).congr_fun
  intro p
  let x := z p
  let c : ℂ := (p : ℕ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hr : c ^ (-(s-1)) = c*x := by
    rw [show -(s-1) = 1 + -s by ring, cpow_add _ _ hc, cpow_one]; rfl
  have hr₂ : c ^ (-(2*s)) = x^2 := by rw [← mul_neg, Complex.cpow_ofNat_mul]; rfl
  have hnorm (w : ℂ) (hw : 1 < w.re) : ‖c^(-w)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hx := hnorm s hs₀
  have hy := hnorm (s-1) hs₁
  have hxx := hnorm (2*s) hs₂
  change ‖x‖ < 1 at hx
  rw [hr] at hy
  rw [hr₂] at hxx
  have hlocal : (∑' j : ℕ, LSeries.term f s ((p : ℕ)^j)) = 1 + (c+1)*x*(1-c*x)⁻¹ := by
    have hg := (hasSum_geometric_of_norm_lt_one hy).mul_left ((c+1)*x)
    have hh := (hasSum_nat_add_iff (f := fun j => LSeries.term f s ((p : ℕ)^j)) 1).mp
      (hg.congr_fun fun j => by
        simp only [ht, f, dedekindPsi_prime_pow p.prop (Nat.succ_pos j),
          Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_pow, mul_pow]
        change c^j * (c+1) * x^(j+1) = _; ring)
    simpa [f, dedekindPsi_one, add_comm] using hh.tsum_eq
  simp only [hlocal]
  change _ * (1-c^(-(2*s)))⁻¹ = (1-x)⁻¹ * (1-c^(-(s-1)))⁻¹
  rw [hr, hr₂]
  have hn {w : ℂ} (hw : ‖w‖ < 1) : 1-w ≠ 0 := fun h => by simp [← sub_eq_zero.mp h] at hw
  field_simp [hn hx, hn hy, hn hxx]; ring

end ArithmeticFunction
