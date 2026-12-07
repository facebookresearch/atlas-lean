/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Ramanujan.Part1Ch3Entry14LagrangeSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial series for the powers of the golden ratio

Specialize Ramanujan's convergent Lagrange series to `p = 3`, `q = 1` and `a = 1/8`.
For the exponent one, nonnegative coefficients and a geometric majorant bound the real
part of the sum between `1` and `9/5`. This selects `2 / Real.goldenRatio` from the cubic.
The negative integer exponents give the signed binomial coefficients, and the second
series is the case `n = 1` with a factor of `1/4`.

## References

* Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the k-Fibonacci Numbers*,
  Journal of Integer Sequences 27 (2024), Article 24.1.1, Corollary 5, p. 8.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Farhi/farhi35.pdf
* Bruce C. Berndt, *Ramanujan's Notebooks, Part I*, Chapter 3, Entry 14, pp. 70–72.
-/

namespace MetaMathlibExt

namespace GoldenRatioBinomialSeriesAux

open scoped BigOperators

private lemma int_choose_factorial (a : ℤ) (k : ℕ) :
    ∏ j ∈ Finset.range k, ((a : ℝ) - j) =
      (k.factorial : ℝ) * ((Ring.choose a k : ℤ) : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a k
  rw [← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at h
  exact_mod_cast h

private noncomputable def lagrangeTerm (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else
    x * (∏ j ∈ Finset.range (k - 1), (x + (k : ℝ) * 3 - ((j + 1 : ℕ) : ℝ))) *
      (1 / 8 : ℝ) ^ k / k.factorial

private noncomputable def cubicWeight (k : ℕ) : ℝ :=
  ((3 * k).factorial : ℝ) / ((k.factorial : ℝ) * (2 * k + 1).factorial) * (1 / 8 : ℝ) ^ k

private lemma cubicWeight_nonneg (k : ℕ) : 0 ≤ cubicWeight k := by
  unfold cubicWeight
  positivity

private lemma lagrangeTerm_one_eq (k : ℕ) : lagrangeTerm 1 k = cubicWeight k := by
  cases k with
  | zero => norm_num [lagrangeTerm, cubicWeight]
  | succ k =>
    have hprod : (∏ j ∈ Finset.range k,
        (1 + ((k + 1 : ℕ) : ℝ) * 3 - ((j + 1 : ℕ) : ℝ))) =
        (((3 * (k + 1)).descFactorial k : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
      push_cast
      ring
    have hfac := Nat.factorial_mul_descFactorial (n := 3 * (k + 1)) (k := k) (by omega)
    rw [show 3 * (k + 1) - k = 2 * (k + 1) + 1 by omega] at hfac
    have hf : ((2 * (k + 1) + 1).factorial : ℝ) * ((3 * (k + 1)).descFactorial k : ℕ) =
        ((3 * (k + 1)).factorial : ℕ) := by exact_mod_cast hfac
    have hden : (0 : ℝ) < (2 * (k + 1) + 1).factorial := by positivity
    have hh : (((3 * (k + 1)).descFactorial k : ℕ) : ℝ) =
        ((3 * (k + 1)).factorial : ℝ) / (2 * (k + 1) + 1).factorial := by
      apply (eq_div_iff hden.ne').2
      rw [mul_comm]
      exact hf
    simp only [lagrangeTerm, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, one_mul, cubicWeight]
    rw [hprod, hh]
    field_simp

private lemma cubicWeight_step (k : ℕ) :
    cubicWeight (k + 1) * (8 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)) =
      cubicWeight k * (3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2)) := by
  have hn : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
  have hd : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
  simp only [cubicWeight, hn, hd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_succ]
  field_simp
  ring

private lemma cubicWeight_ratio (k : ℕ) :
    cubicWeight (k + 1) ≤ (27 / 32 : ℝ) * cubicWeight k := by
  let d : ℝ := 8 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)
  have hd : 0 < d := by dsimp [d]; positivity
  apply (le_of_mul_le_mul_right · hd)
  rw [show cubicWeight (k + 1) * d =
    cubicWeight k * (3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2)) from cubicWeight_step k]
  have hkd : (3 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ≤ (27 / 32) * d := by
    dsimp [d]
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  calc
    cubicWeight k * (3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2)) ≤
        cubicWeight k * ((27 / 32) * d) := mul_le_mul_of_nonneg_left hkd (cubicWeight_nonneg k)
    _ = (27 / 32) * cubicWeight k * d := by ring

private lemma cubicWeight_tail_bound (k : ℕ) :
    cubicWeight (k + 1) ≤ (1 / 8 : ℝ) * (27 / 32 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [cubicWeight, Nat.factorial_succ]
  | succ k ih =>
    calc
      cubicWeight (k + 1 + 1) ≤ (27 / 32 : ℝ) * cubicWeight (k + 1) :=
        cubicWeight_ratio (k + 1)
      _ ≤ (27 / 32 : ℝ) * ((1 / 8 : ℝ) * (27 / 32 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 8 : ℝ) * (27 / 32 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma lagrangeTerm_neg_succ (n k : ℕ) :
    lagrangeTerm (-(n : ℝ)) (k + 1) =
      (-(n : ℝ) / 8) * (1 / ((k : ℝ) + 1) *
        ((Ring.choose ((3 * k + 2 : ℕ) - (n : ℤ)) k : ℤ) : ℝ) / 2 ^ (3 * k)) := by
  simp only [lagrangeTerm, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel_right]
  have hcast (j : ℕ) : -(n : ℝ) + ((k + 1 : ℕ) : ℝ) * 3 - ((j + 1 : ℕ) : ℝ) =
      (((3 * k + 2 : ℕ) - (n : ℤ) : ℤ) : ℝ) - j := by
    push_cast
    ring
  simp only [hcast]
  rw [int_choose_factorial, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hp : (8 : ℝ) ^ k ≠ 0 := by positivity
  norm_num [one_div_pow]
  field_simp


private lemma hasSum_re {f : ℕ → ℝ} {z : ℂ} (hf : HasSum (fun k => (f k : ℂ)) z) :
    HasSum f z.re := by
  have h := hf.map Complex.reCLM Complex.reCLM.continuous
  have hfun : ((Complex.reCLM : ℂ → ℝ) ∘ fun k => (f k : ℂ)) = f := by
    funext k
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hfun] at h
  simpa only [Complex.reCLM_apply] using h

open MathlibExt.NumberTheory.Ramanujan.Part1Ch3.Entry14LagrangeSeries in
private lemma lagrange_specialization : ∃ L : ℂ,
    (1 / 8 : ℂ) * Complex.exp (3 * L) - Complex.exp L + 1 = 0 ∧
    ∀ x : ℝ, HasSum (fun k => ((lagrangeTerm x k : ℝ) : ℂ)) (Complex.exp ((x : ℂ) * L)) := by
  have hb : ‖(1 / 8 : ℂ)‖ ≤ (3 : ℝ) ^ (-(3 : ℝ) / 1) *
      |(3 : ℝ) - 1| ^ (((3 : ℝ) - 1) / 1) := by
    rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  obtain ⟨L, heq, hs⟩ :=
    ramanujan_part1_ch3_entry14_lagrange_series 3 1 (by norm_num) (by norm_num)
      (by norm_num) (1 / 8) hb
  refine ⟨L, ?_, fun x => ?_⟩
  · norm_num at heq ⊢
    exact heq
  · have hs' := hs x
    convert hs' using 1
    funext k
    by_cases hk : k = 0
    · simp [lagrangeTerm, hk]
    · simp only [lagrangeTerm, hk, ite_false, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      push_cast
      simp only [mul_one]

private lemma exp_eq_goldenRatio_div (L : ℂ)
    (heq : (1 / 8 : ℂ) * Complex.exp (3 * L) - Complex.exp L + 1 = 0)
    (hs : HasSum (fun k => ((lagrangeTerm 1 k : ℝ) : ℂ)) (Complex.exp ((1 : ℂ) * L))) :
    Complex.exp L = ((2 / Real.goldenRatio : ℝ) : ℂ) := by
  let y := Complex.exp L
  have hs' : HasSum cubicWeight y.re := by
    have hfun : lagrangeTerm 1 = cubicWeight := funext lagrangeTerm_one_eq
    have hr := hasSum_re hs
    rw [hfun] at hr
    simpa only [one_mul, y] using hr
  have htail : HasSum (fun k => cubicWeight (k + 1)) (y.re - 1) := by
    have hh := (hasSum_nat_add_iff' 1).2 hs'
    simpa [cubicWeight] using hh
  have hlo : 1 ≤ y.re := by
    have hz : 0 ≤ ∑' k : ℕ, cubicWeight (k + 1) := tsum_nonneg fun k => cubicWeight_nonneg _
    rw [htail.tsum_eq] at hz
    linarith
  have hhi : y.re < 2 := by
    have hr : |(27 / 32 : ℝ)| < 1 := by norm_num
    have hg := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 / 8)
    have hle := htail.summable.tsum_le_tsum cubicWeight_tail_bound hg.summable
    rw [htail.tsum_eq, hg.tsum_eq] at hle
    norm_num at hle
    linarith
  have hexp : Complex.exp (3 * L) = y ^ 3 := by
    simpa only [Nat.cast_ofNat, y] using Complex.exp_nat_mul L 3
  rw [hexp] at heq
  have hcub : y ^ 3 - 8 * y + 8 = 0 := by
    change (1 / 8 : ℂ) * y ^ 3 - y + 1 = 0 at heq
    linear_combination 8 * heq
  let u : ℝ := 2 / Real.goldenRatio
  have hup : 0 < u := div_pos (by norm_num) Real.goldenRatio_pos
  have aux (x : ℝ) (hx : x ≠ 0) (hx2 : x ^ 2 = x + 1) :
      (2 / x) ^ 2 + 2 * (2 / x) - 4 = 0 := by
    field_simp
    nlinarith only [hx2]
  have hu : u ^ 2 + 2 * u - 4 = 0 :=
    aux _ Real.goldenRatio_ne_zero Real.goldenRatio_sq
  have huC : (u : ℂ) ^ 2 + 2 * (u : ℂ) - 4 = 0 := by exact_mod_cast hu
  have hh : (y - 2) * (y - (u : ℂ)) * (y + u + 2) = 0 := by
    linear_combination hcub - (y - 2) * huC
  rcases mul_eq_zero.mp hh with hz | hz
  · rcases mul_eq_zero.mp hz with htwo | hroot
    · have hb := congrArg Complex.re (sub_eq_zero.mp htwo)
      norm_num at hb
      linarith
    · exact sub_eq_zero.mp hroot
  · have hb := congrArg Complex.re hz
    have htwo : (2 : ℂ).re = 2 := by norm_num
    simp only [Complex.add_re, Complex.ofReal_re, htwo, Complex.zero_re] at hb
    linarith

private noncomputable def farhiSummand (n k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) * ((Ring.choose ((3 * k + 2 : ℕ) - (n : ℤ)) k : ℤ) : ℝ) / 2 ^ (3 * k)

private lemma series_first : ∀ n : ℕ, 1 ≤ n → ∃ S : ℝ, HasSum (farhiSummand n) S ∧
    Real.goldenRatio ^ n = 2 ^ n - n * (2 : ℝ) ^ ((n : ℤ) - 3) * S := by
  obtain ⟨L, hroot, hs⟩ := lagrange_specialization
  have he := exp_eq_goldenRatio_div L hroot (hs 1)
  intro n hn
  have hnpos : 0 < n := by omega
  have hnz : (n : ℝ) ≠ 0 := by positivity
  have hx : Complex.exp ((-(n : ℂ)) * L) = ((Real.goldenRatio / 2 : ℝ) ^ n : ℝ) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_nat_mul, he, ← inv_pow,
      ← Complex.ofReal_inv, inv_div, ← Complex.ofReal_pow]
  have hreal : HasSum (lagrangeTerm (-(n : ℝ))) ((Real.goldenRatio / 2) ^ n) := by
    have hr := hasSum_re (hs (-(n : ℝ)))
    simp only [Complex.ofReal_neg, Complex.ofReal_natCast, hx, Complex.ofReal_re] at hr
    exact hr
  have htail : HasSum (fun k => (-(n : ℝ) / 8) * farhiSummand n k)
      ((Real.goldenRatio / 2) ^ n - 1) := by
    have hh := (hasSum_nat_add_iff' 1).2 hreal
    simpa only [Finset.sum_range_one, lagrangeTerm_neg_succ, farhiSummand,
      show lagrangeTerm (-(n : ℝ)) 0 = 1 by simp [lagrangeTerm]] using hh
  let a : ℝ := -(n : ℝ) / 8
  have haz : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnz) (by norm_num)
  let S := a⁻¹ * ((Real.goldenRatio / 2) ^ n - 1)
  refine ⟨S, ?_, ?_⟩
  · simpa only [S, a, ← mul_assoc, inv_mul_cancel₀ haz, one_mul] using htail.mul_left a⁻¹
  · have reformulate (x : ℝ) : x ^ n = 2 ^ n - n * (2 : ℝ) ^ ((n : ℤ) - 3) *
        (a⁻¹ * ((x / 2) ^ n - 1)) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_pow]
      dsimp only [a]
      norm_num
      have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
    exact reformulate Real.goldenRatio

private lemma series_second :
    HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) * ((3 * ℓ + 1).choose ℓ : ℝ) / 2 ^ (3 * ℓ + 2))
      (2 - Real.goldenRatio) := by
  obtain ⟨S, hs, hv⟩ := series_first 1 (by decide)
  norm_num at hv
  have hval : (1 / 4 : ℝ) * S = 2 - Real.goldenRatio := by linarith
  have hsum := hs.mul_left (1 / 4 : ℝ)
  rw [hval] at hsum
  have hfun : (fun k => (1 / 4 : ℝ) * farhiSummand 1 k) =
      (fun k : ℕ => 1 / ((k : ℝ) + 1) * ((3 * k + 1).choose k : ℝ) / 2 ^ (3 * k + 2)) := by
    funext k
    unfold farhiSummand
    have htop : ((3 * k + 2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = ((3 * k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [htop, Ring.choose_natCast, Int.cast_natCast, pow_add]
    norm_num
    ring
  rwa [hfun] at hsum

end GoldenRatioBinomialSeriesAux

/-- **Binomial series for the powers of the golden ratio.** Let $\varphi = (1 + \sqrt{5})/2$ be
the golden ratio, and for an integer $x$ and a natural number $j$ let
$\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. For every natural number $n \ge 1$ the series
$S_n = \sum_{\ell \ge 0} \frac{1}{\ell + 1} \binom{3\ell + 2 - n}{\ell} 2^{-3\ell}$ converges
absolutely and $\varphi^n = 2^n - n \, 2^{n-3} S_n$. Moreover, the series
$\sum_{\ell \ge 0} \frac{1}{\ell + 1} \binom{3\ell + 1}{\ell} 2^{-(3\ell + 2)}$ converges
absolutely to $2 - \varphi$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Corollary 5
(`jis-2024-24.1.1-cor-5`). -/
public theorem goldenRatio_pow_eq_binomial_series :
    (∀ n : ℕ, 1 ≤ n → ∃ S : ℝ, HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
        ((Ring.choose ((3 * ℓ + 2 : ℕ) - (n : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ)) S ∧
      Real.goldenRatio ^ n = 2 ^ n - n * (2 : ℝ) ^ ((n : ℤ) - 3) * S) ∧
    HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) * ((3 * ℓ + 1).choose ℓ : ℝ) / 2 ^ (3 * ℓ + 2))
      (2 - Real.goldenRatio) :=
  ⟨GoldenRatioBinomialSeriesAux.series_first, GoldenRatioBinomialSeriesAux.series_second⟩

end MetaMathlibExt
