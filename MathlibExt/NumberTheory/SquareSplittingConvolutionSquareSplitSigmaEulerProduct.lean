/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareSplittingConvolution
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import all MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitTotientFormula
import all MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountLSeries
import MathlibExt.NumberTheory.SquareSplittingConvolution.DivisorProperties
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Euler product for the square-splitting divisor sum

At even prime exponents the local series is the Cauchy product of two geometric series.
The odd exponents supply the numerator. For absolute convergence we compare with the
square-splitting divisor count at a shifted argument.
-/

namespace MetaMathlibExt
namespace SquareSplitSigma

private noncomputable abbrev divisorSum (β : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) ^ β

private noncomputable abbrev coeff (α : ℂ) (n : ℕ) : ℂ :=
  divisorSum α (squareSplitU n) * divisorSum (2 * α) (squareSplitV n)

private theorem coeff_one (α : ℂ) : coeff α 1 = 1 := by
  simp [coeff, divisorSum, squareSplitU_one, squareSplitV_one]

private theorem divisorSum_mul (β : ℂ) {m n : ℕ} (h : m.Coprime n) :
    divisorSum β (m * n) = divisorSum β m * divisorSum β n := by
  classical
  simp only [divisorSum, Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors,
    Finset.sum_product, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Finset.sum_mul_sum]

private theorem coeff_mul (α : ℂ) {m n : ℕ} (h : m.Coprime n) :
    coeff α (m * n) = coeff α m * coeff α n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.coprime_zero_left n).mp h, coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(Nat.coprime_zero_right m).mp h, coeff_one]
  rw [coeff, squareSplitU_mul_of_coprime m n h, squareSplitV_mul_of_coprime m n h,
    divisorSum_mul _ (h.of_dvd (squareSplitU_dvd m hm) (squareSplitU_dvd n hn)),
    divisorSum_mul _ (h.of_dvd (squareSplitV_dvd m hm) (squareSplitV_dvd n hn))]
  unfold coeff
  ring

private theorem divisorSum_prime_pow (β : ℂ) {p : ℕ} (hp : p.Prime) (b : ℕ) :
    divisorSum β (p ^ b) = ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ ((j : ℂ) * β) := by
  simp [divisorSum, Nat.divisors_prime_pow hp, ← Complex.natCast_cpow_natCast_mul]

private theorem prime_values (α : ℂ) {p : ℕ} (hp : p.Prime) (b : ℕ) :
    coeff α (p ^ (2 * b)) = ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α) ∧
    coeff α (p ^ (2 * b + 1)) =
      (1 + (p : ℂ) ^ α) * ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α) := by
  have hv : divisorSum (2 * α) (p ^ b) =
      ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α) := by
    rw [divisorSum_prime_pow _ hp]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hp' : divisorSum α p = 1 + (p : ℂ) ^ α := by
    simpa [Finset.sum_range_succ] using divisorSum_prime_pow α hp 1
  simp only [coeff, squareSplitU_prime_pow _ _ hp, squareSplitV_prime_pow _ _ hp,
    show (2 * b) % 2 = 0 by omega, show (2 * b + 1) % 2 = 1 by omega,
    show (2 * b) / 2 = b by omega, show (2 * b + 1) / 2 = b by omega,
    pow_zero, pow_one, hp', hv]
  simp [divisorSum]

-- Each divisor contributes at most m^r when r is nonnegative and dominates Re β.
private theorem norm_divisorSum (β : ℂ) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (hβ : β.re ≤ r) :
    ‖divisorSum β m‖ ≤ (m.divisors.card : ℝ) * (m : ℝ) ^ r := by
  calc
    ‖divisorSum β m‖ ≤ ∑ d ∈ m.divisors, ‖(d : ℂ) ^ β‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors, (m : ℝ) ^ r := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hd)]
      have hdm := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.dvd_of_mem_divisors hd)
      exact (Real.rpow_le_rpow_of_exponent_le hd₁ hβ).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdm) hr)
    _ = _ := by simp

private theorem norm_coeff (α : ℂ) {n : ℕ} (hn : n ≠ 0) :
    ‖coeff α n‖ ≤ ((squareSplitDivisors n).card : ℝ) * (n : ℝ) ^ (max 0 α.re) := by
  let r := max 0 α.re
  have hr : 0 ≤ r := le_max_left ..
  have ha : α.re ≤ r := le_max_right ..
  have hv := norm_divisorSum (2 * α) (squareSplitV n) (r := 2 * r) (by positivity)
    (by simpa using mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2 by norm_num))
  rw [coeff, norm_mul, (squareSplitDivisors_properties.2.2 n hn).1, Nat.cast_mul]
  refine (mul_le_mul (norm_divisorSum α _ hr ha) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  have hsplit : (squareSplitU n : ℝ) * (squareSplitV n : ℝ) ^ 2 = n := by
    exact_mod_cast squareSplitU_mul_squareSplitV_sq hn
  change _ = _ * (n : ℝ) ^ r
  rw [← hsplit, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity)]
  exact mul_mul_mul_comm ..

private theorem summable_coeff {α s : ℂ} (hs : max 1 (1 + α.re) < s.re) :
    LSeriesSummable (coeff α) s := by
  let r := max 0 α.re
  have ht : 1 < (s - (r : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, r]
    rcases le_total α.re 0 with h | h
    · rw [max_eq_left h]
      linarith [lt_of_le_of_lt (le_max_left _ _) hs]
    · rw [max_eq_right h]
      linarith [lt_of_le_of_lt (le_max_right _ _) hs]
  have htau := squareSplitDivisorCount_LSeries.tauStar_summable ht
  apply htau.norm.of_norm_bounded
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.sub_re, Complex.ofReal_re,
    Real.rpow_sub hn', squareSplitDivisorCount_LSeries.tauStar, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_coeff α hn) (by positivity)).trans_eq ?_
  simp [div_eq_mul_inv, r, mul_comm, mul_left_comm]

private theorem geometric_prefix {x z : ℂ} (hw : ‖x * z‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun b : ℕ => (∑ j ∈ Finset.range (b + 1), x ^ j) * z ^ b)
      ((1 - x * z)⁻¹ * (1 - z)⁻¹) := by
  have ha := hasSum_geometric_of_norm_lt_one hw
  have hb := hasSum_geometric_of_norm_lt_one hz
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq, hb.tsum_eq] at hprod
  have h : HasSum (fun b : ℕ => ∑ j ∈ Finset.range (b + 1), (x * z) ^ j * z ^ (b - j))
      ((1 - x * z)⁻¹ * (1 - z)⁻¹) := by
    rw [hprod]
    apply Summable.hasSum
    by_contra hdiv
    rw [tsum_eq_zero_of_not_summable hdiv] at hprod
    exact (mul_ne_zero (inv_ne_zero (isUnit_one_sub_of_norm_lt_one hw).ne_zero)
      (inv_ne_zero (isUnit_one_sub_of_norm_lt_one hz).ne_zero)) hprod
  apply h.congr_fun
  intro b
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [mul_pow, mul_assoc, ← pow_add, show j + (b - j) = b by omega]

private theorem local_factor {α s : ℂ} (hs : max 1 (1 + α.re) < s.re) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => coeff α (p ^ k) * (p : ℂ) ^ (-(k * s)))
      ((1 + (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(s - α))) /
        ((1 - (p : ℂ) ^ (-(2 * s))) * (1 - (p : ℂ) ^ (-(2 * s - 2 * α))))) := by
  let x := (p : ℂ) ^ (2 * α)
  let z := (p : ℂ) ^ (-(2 * s))
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hshift : x * z = (p : ℂ) ^ (-(2 * s - 2 * α)) := by
    rw [← Complex.cpow_add _ _ h0]
    congr 1
    ring
  have hs₁ := lt_of_le_of_lt (le_max_left _ _) hs
  have hs₂ := lt_of_le_of_lt (le_max_right _ _) hs
  have small (t : ℂ) (ht : 1 < t.re) : ‖(p : ℂ) ^ (-t)‖ < 1 :=
    (Complex.norm_prime_cpow_le_one_half ⟨p, hp⟩ ht).trans_lt (by norm_num)
  have hG := geometric_prefix (x := x) (z := z)
    (by rw [hshift]; apply small; simp; linarith) (by apply small; simp; linarith)
  let D := (1 - z) * (1 - x * z)
  have hD : (1 - x * z)⁻¹ * (1 - z)⁻¹ = 1 / D := by simp [D, div_eq_mul_inv, mul_comm]
  rw [hD] at hG
  let term := fun k : ℕ => coeff α (p ^ k) * (p : ℂ) ^ (-(k * s))
  have hcoeff (b : ℕ) : (∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α)) =
      ∑ j ∈ Finset.range (b + 1), x ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.cpow_nat_mul]
    congr 1
    ring
  have hpow (b : ℕ) : (p : ℂ) ^ (-(((2 * b : ℕ) : ℂ) * s)) = z ^ b := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have he : HasSum (fun b => term (2 * b)) (1 / D) := by
    apply hG.congr_fun
    intro b
    simp only [term, (prime_values α hp b).1, hpow, hcoeff]
  let c := (1 + (p : ℂ) ^ α) * (p : ℂ) ^ (-s)
  have ho : HasSum (fun b => term (2 * b + 1)) (c * (1 / D)) := by
    apply (hG.mul_left c).congr_fun
    intro b
    have e : -(((2 * b + 1 : ℕ) : ℂ) * s) = -( ((2 * b : ℕ) : ℂ) * s) + -s := by
      push_cast
      ring
    simp only [term, (prime_values α hp b).2, hcoeff, e, Complex.cpow_add _ _ h0, hpow, c]
    ring
  have hc : c = (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(s - α)) := by
    dsimp [c]
    rw [add_mul, one_mul, ← Complex.cpow_add _ _ h0]
    congr 2
    ring
  have h := HasSum.even_add_odd (f := term) he ho
  convert h using 1
  simp only [hc, D, hshift, z, div_eq_mul_inv, one_mul]
  ring

private theorem term_mul (α s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    LSeries.term (coeff α) s (m * n) = LSeries.term (coeff α) s m * LSeries.term (coeff α) s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.term_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
    LSeries.term_of_ne_zero hn, coeff_mul α h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    div_mul_div_comm]

private theorem numerator_multipliable {s α : ℂ} (hs : max 1 (1 + α.re) < s.re) :
    Multipliable fun p : Nat.Primes => 1 + ((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s - α)) := by
  have hnorm (t : ℂ) (ht : 1 < t.re) : Summable (fun p : Nat.Primes => ‖((p : ℕ) : ℂ) ^ (-t)‖) := by
    apply (Nat.Primes.summable_rpow.mpr (by linarith : -t.re < -1)).congr
    intro p
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
  rw [show (fun p : Nat.Primes => 1 + ((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s - α))) =
      (fun p : Nat.Primes => 1 + (((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s - α)))) from
    funext fun _ => add_assoc ..]
  apply multipliable_one_add_of_summable
  apply ((hnorm s (lt_of_le_of_lt (le_max_left _ _) hs)).add
    (hnorm (s - α) (by simp; linarith [lt_of_le_of_lt (le_max_right _ _) hs]))).of_nonneg_of_le
  · exact fun _ => norm_nonneg _
  · exact fun _ => norm_add_le _ _

private theorem global_factor {α s : ℂ} (hs : max 1 (1 + α.re) < s.re) :
    LSeries (coeff α) s = riemannZeta (2 * s) * riemannZeta (2 * s - 2 * α) *
      ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s - α))) := by
  have h1 : LSeries.term (coeff α) s 1 = 1 := by
    simp [LSeries.term_of_ne_zero, coeff_one]
  have hs₁ := lt_of_le_of_lt (le_max_left _ _) hs
  have hs₂ := lt_of_le_of_lt (le_max_right _ _) hs
  have hZ := riemannZeta_eulerProduct_hasProd (s := 2 * s) (by simp; linarith)
  have hW := riemannZeta_eulerProduct_hasProd (s := 2 * s - 2 * α) (by simp; linarith)
  have hP := (hZ.mul hW).mul (numerator_multipliable hs).hasProd
  have hE := EulerProduct.eulerProduct_hasProd h1 (term_mul α s) (summable_coeff hs).norm
    (LSeries.term_zero _ _)
  change (∑' n, LSeries.term (coeff α) s n) = _
  rw [← hP.tprod_eq, ← hE.tprod_eq]
  apply tprod_congr
  intro p
  have heq (k : ℕ) : LSeries.term (coeff α) s ((p : ℕ) ^ k) =
      coeff α ((p : ℕ) ^ k) * ((p : ℕ) : ℂ) ^ (-((k : ℂ) * s)) := by
    rw [LSeries.term_of_ne_zero (pow_ne_zero k p.2.ne_zero), Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [tsum_congr heq, (local_factor hs p.2).tsum_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SquareSplitSigma

open SquareSplitSigma

/-- **A square-splitting divisor function and its Euler product.** Let
$\alpha \in \mathbb{C}$, let $\sigma_\beta(m) = \sum_{d \mid m} d^\beta$ for $\beta \in \mathbb{C}$
(complex powers), and let $f(n) = \sigma_\alpha(u(n))\,\sigma_{2\alpha}(v(n))$, where $u(n)$ is
the product of the primes dividing $n$ to an odd power and $v(n)$ is the positive integer with
$n = u(n)\,v(n)^2$. Then $f(1) = 1$ and $f(mn) = f(m)\,f(n)$ for all coprime $m$ and $n$. For
every prime $p$ and every $b \ge 0$, $f(p^{2b}) = \sum_{j=0}^{b} p^{2j\alpha}$ and
$f(p^{2b+1}) = (1 + p^\alpha) \sum_{j=0}^{b} p^{2j\alpha}$. For every complex $s$ with
$\operatorname{Re} s > \max(1, 1 + \operatorname{Re} \alpha)$, for every prime $p$
$$\sum_{k \ge 0} \frac{f(p^k)}{p^{ks}}
= \frac{1 + p^{-s} + p^{-(s-\alpha)}}{(1 - p^{-2s})(1 - p^{-(2s-2\alpha)})},$$
the series $\sum_{n \ge 1} f(n)\,n^{-s}$ converges absolutely, and
$$\sum_{n \ge 1} \frac{f(n)}{n^s}
= \zeta(2s)\,\zeta(2s - 2\alpha) \prod_p \left(1 + p^{-s} + p^{-(s-\alpha)}\right).$$

The paper identifies $f$ with its divisor function $\sigma_{\star,\alpha}$; that identification is
not part of this statement.

Source: Champak Talukdar and Helen K. Saikia, *A Square-Splitting
A-Convolution of Narkiewicz Type*, INTEGERS 26 (2026), Article A56, Theorem 6
(`integers-2026-A56-thm-6`). -/
public theorem squareSplitSigma_multiplicative_eulerProduct (α : ℂ) :
    let σ : ℂ → ℕ → ℂ := fun β m => ∑ d ∈ m.divisors, (d : ℂ) ^ β
    let f : ℕ → ℂ := fun n => σ α (squareSplitU n) * σ (2 * α) (squareSplitV n)
    f 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) ∧
    (∀ p : ℕ, p.Prime → ∀ b : ℕ,
      f (p ^ (2 * b)) = ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α) ∧
      f (p ^ (2 * b + 1)) =
        (1 + (p : ℂ) ^ α) * ∑ j ∈ Finset.range (b + 1), (p : ℂ) ^ (2 * j * α)) ∧
    ∀ s : ℂ, max 1 (1 + α.re) < s.re →
      (∀ p : ℕ, p.Prime →
        HasSum (fun k : ℕ => f (p ^ k) * (p : ℂ) ^ (-(k * s)))
          ((1 + (p : ℂ) ^ (-s) + (p : ℂ) ^ (-(s - α))) /
            ((1 - (p : ℂ) ^ (-(2 * s))) * (1 - (p : ℂ) ^ (-(2 * s - 2 * α)))))) ∧
      LSeriesSummable f s ∧
      LSeries f s = riemannZeta (2 * s) * riemannZeta (2 * s - 2 * α) *
        ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s) + ((p : ℕ) : ℂ) ^ (-(s - α))) := by
  refine ⟨coeff_one α, fun _ _ h => coeff_mul α h, fun _ hp b => prime_values α hp b, ?_⟩
  intro s hs
  exact ⟨fun _ hp => local_factor hs hp, summable_coeff hs, global_factor hs⟩

end MetaMathlibExt
