/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.NumberTheory.LSeries.Deriv
import MathlibExt.NumberTheory.SiegelWalfisz.LogDerivative
import MathlibExt.NumberTheory.SiegelWalfisz.PerronSquare

/-!
# Logarithmically weighted sums from bounds on a Dirichlet series right of `Re s = 1`

By Perron's formula with the kernel $1/s^2$ (`sum_mul_log_eq_integral`),
$\sum_{n \le x} a_n \log(x/n)$ is $x^\sigma/(2\pi)$ times the integral of $e^{it\log x} H(t)$ with
$H(t) = F(\sigma + it)/(\sigma + it)^2$. Integrating by parts $k$ times
(`norm_integral_exp_mul_I_le`) gains $(\log x)^{-k}$, and Leibniz's rule bounds $H^{(k)}$ by the
derivatives of $F$ on the line times $(1 + |t|)^{-2}$; the logarithmic growth in $t$ is absorbed
by $(1 + |t|)^{1/2}$, leaving the integrable weight $(1 + |t|)^{-3/2}$.

## Main results

* `exists_norm_sum_mul_log_le`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, Chapter 17.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex MeasureTheory Filter

/-- For $y \ge 1$ and $0 < \varepsilon \le 1$, $1 + \log y \le y^\varepsilon / \varepsilon$. -/
private lemma one_add_log_le_rpow_div {y ε : ℝ} (hy : 1 ≤ y) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log y ≤ y ^ ε / ε := by
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y ^ ε) ≤ y ^ ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hy0] at h1
  have h2 : 1 ≤ y ^ ε := Real.one_le_rpow hy hε.le
  rw [le_div_iff₀ hε]
  nlinarith

/-- The weight bound: $\log(Q(|t|+3))^K \le C_K \log(3Q)^K (1 + |t|)^{1/2}$. -/
private lemma log_rpow_le (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ Q t : ℝ, 1 ≤ Q →
    Real.log (Q * (|t| + 3)) ^ K ≤ C * Real.log (3 * Q) ^ K * (1 + |t|) ^ (1 / 2 : ℝ) := by
  set ε : ℝ := 1 / (2 * K + 2)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hεK : ε * K ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  refine ⟨(1 / ε) ^ K * 2, by positivity, fun Q t hQ => ?_⟩
  have h3Q : 1 ≤ Real.log (3 * Q) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    nlinarith
  have hy : 1 ≤ |t| + 3 := by have := abs_nonneg t; linarith
  have hlog1 : Real.log (Q * (|t| + 3)) ≤ Real.log (3 * Q) * (1 + Real.log (|t| + 3)) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have hl : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg hy
    have hQ3 : Real.log Q ≤ Real.log (3 * Q) :=
      Real.log_le_log (by positivity) (by linarith)
    nlinarith
  have hpos : 0 ≤ Real.log (Q * (|t| + 3)) := Real.log_nonneg (by nlinarith)
  calc Real.log (Q * (|t| + 3)) ^ K
      ≤ (Real.log (3 * Q) * (1 + Real.log (|t| + 3))) ^ K :=
        Real.rpow_le_rpow hpos hlog1 hK
    _ = Real.log (3 * Q) ^ K * (1 + Real.log (|t| + 3)) ^ K := by
        have h0 : 0 ≤ 1 + Real.log (|t| + 3) := by have := Real.log_nonneg hy; linarith
        exact Real.mul_rpow (by linarith) h0
    _ ≤ Real.log (3 * Q) ^ K * ((|t| + 3) ^ ε / ε) ^ K := by
        gcongr
        · have := Real.log_nonneg hy; linarith
        · exact one_add_log_le_rpow_div hy hε hε1
    _ = Real.log (3 * Q) ^ K * ((1 / ε) ^ K * (|t| + 3) ^ (ε * K)) := by
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)]
        ring
    _ ≤ Real.log (3 * Q) ^ K * ((1 / ε) ^ K * (3 * (1 + |t|)) ^ (1 / 2 : ℝ)) := by
        gcongr
        calc (|t| + 3) ^ (ε * K) ≤ (|t| + 3) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hy hεK
          _ ≤ (3 * (1 + |t|)) ^ (1 / 2 : ℝ) := by
              gcongr; have := abs_nonneg t; linarith
    _ ≤ (1 / ε) ^ K * 2 * Real.log (3 * Q) ^ K * (1 + |t|) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
        have : 0 ≤ Real.log (3 * Q) ^ K * (1 / ε) ^ K * (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
        nlinarith

/-- Derivatives of $s \mapsto s^{-2}$: $|(s^{-2})^{(m)}| \le (m+1)!/|s|^2$ for $|s| \ge 1$. -/
private lemma norm_iteratedDeriv_zpow_neg_two_le (m : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖iteratedDeriv m (fun z : ℂ => z ^ (-2 : ℤ)) s‖ ≤ (m + 1).factorial / ‖s‖ ^ 2 := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow, norm_mul, norm_zpow]
  have hprod : ‖∏ i ∈ Finset.range m, (((-2 : ℤ) : ℂ) - i)‖ = (m + 1).factorial := by
    rw [norm_prod]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1)]
      have : ‖(((-2 : ℤ) : ℂ) - (m : ℂ))‖ = (m + 2 : ℝ) := by
        rw [show (((-2 : ℤ) : ℂ) - (m : ℂ)) = -(((m + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        push_cast; ring
      rw [this]; push_cast; ring
  rw [hprod, div_eq_mul_inv]
  gcongr
  have hs0 : 0 < ‖s‖ := by linarith
  rw [show (-2 : ℤ) - m = -((2 + m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow, ← inv_pow]
  have hinv : ‖s‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  exact pow_le_pow_of_le_one (by positivity) hinv (by omega)

/-- **Logarithmically weighted partial sums.** For every $k \ge 0$ and $K \ge 0$ there is $C > 0$
with the following property. Let $F(s) = \sum_n a_n n^{-s}$ converge absolutely for
$\operatorname{Re} s > 1$, let $1 < \sigma \le 2$, $Q \ge 1$, and suppose that
$|F^{(j)}(\sigma + it)| \le M \log\bigl(Q(|t| + 3)\bigr)^K$ for all real $t$ and $0 \le j \le k$.
Then for every $x > 1$,
$$\Bigl|\sum_{1 \le n \le x} a_n \log\frac{x}{n}\Bigr| \le
C x^\sigma M \frac{\log(3Q)^K}{(\log x)^k}.$$

Source: Perron's formula with the kernel $1/s^2$ followed by $k$ integrations by parts along the
line $\operatorname{Re} s = \sigma$; compare H. Davenport, *Multiplicative Number Theory*, 3rd ed.,
Chapter 17. -/
theorem exists_norm_sum_mul_log_le (k : ℕ) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℕ → ℂ) (σ Q M x : ℝ), 1 < σ → σ ≤ 2 → 1 ≤ Q → 1 < x →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) →
      (∀ j ≤ k, ∀ t : ℝ,
        ‖iteratedDeriv j (LSeries a) (σ + t * I)‖ ≤ M * Real.log (Q * (|t| + 3)) ^ K) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (Real.log (x / n) : ℂ)‖ ≤
        C * x ^ σ * M * Real.log (3 * Q) ^ K / Real.log x ^ k := by
  obtain ⟨CL, hCL, hlog⟩ := log_rpow_le K hK
  set W : ℝ → ℝ := fun t => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))
  have hWint : Integrable W := integrable_one_add_norm (by norm_num)
  have hB : ∀ j ≤ k, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (j - i + 1).factorial ≤
      (k + 1).factorial * 2 ^ k := by
    intro j hj
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (j - i + 1).factorial
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (k + 1).factorial := by
          gcongr with i hi
          omega
      _ = (k + 1).factorial * 2 ^ j := by
          rw [← Finset.sum_mul, mul_comm]; congr 1; exact_mod_cast Nat.sum_range_choose j
      _ ≤ (k + 1).factorial * 2 ^ k := by
          gcongr; norm_num
  set D : ℝ := (k + 1).factorial * 2 ^ k * 2 * CL * 2
  have hD : 0 < D := by positivity
  refine ⟨D * (∫ t, W t) / (2 * Real.pi) + 1, by
    have : 0 ≤ ∫ t, W t := integral_nonneg fun t => by positivity
    positivity, ?_⟩
  intro a σ Q M x hσ1 hσ2 hQ hx hsum hder
  have hσ0 : 0 < σ := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hM : 0 ≤ M := by
    have h := hder 0 (Nat.zero_le _) 0
    have hl : 0 < Real.log (Q * (|(0 : ℝ)| + 3)) ^ K :=
      Real.rpow_pos_of_pos (Real.log_pos (by simp; nlinarith)) _
    have h0 : 0 * Real.log (Q * (|(0 : ℝ)| + 3)) ^ K ≤ M * Real.log (Q * (|(0 : ℝ)| + 3)) ^ K := by
      rw [zero_mul]; exact (norm_nonneg _).trans h
    exact le_of_mul_le_mul_right h0 hl
  -- the region and the function G
  set U : Set ℂ := {s | 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have habs : LSeries.abscissaOfAbsConv a ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => hsum y (by simpa)
  have hFdiff : DifferentiableOn ℂ (LSeries a) U := fun s hs =>
    (LSeries_differentiableOn a s (lt_of_le_of_lt habs (by exact_mod_cast hs))).mono
      (fun z hz => lt_of_le_of_lt habs (by exact_mod_cast hz))
  set G : ℂ → ℂ := fun z => LSeries a z * z ^ (-2 : ℤ)
  have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz h => by simp [U, h] at hz; linarith
  have hGdiff : DifferentiableOn ℂ G U :=
    hFdiff.mul fun z hz =>
      (differentiableAt_zpow.mpr (Or.inl (hU0 z hz))).differentiableWithinAt
  have hline : ∀ u : ℝ, (σ : ℂ) + u * I ∈ U := fun u => by simp [U, hσ1]
  set H : ℝ → ℂ := fun t => G (σ + t * I)
  -- smoothness of H
  have hHcd : ContDiff ℝ k H := by
    have h1 : ContDiffOn ℂ k G U := (hGdiff.contDiffOn hU).of_le le_top
    have h2 : ContDiffOn ℝ k G U := h1.restrict_scalars ℝ
    exact h2.comp_contDiff
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)) hline
  -- pointwise bounds on the derivatives of H
  have hHder : ∀ j ≤ k, ∀ t : ℝ, ‖iteratedDeriv j H t‖ ≤ D * M * Real.log (3 * Q) ^ K * W t := by
    intro j hj t
    set s : ℂ := σ + t * I
    have hs : s ∈ U := hline t
    have hsn : 1 + |t| ≤ 2 * ‖s‖ ^ 2 / (1 + |t|) := by
      have hn : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [s]; ring
      rw [le_div_iff₀ (by positivity), hn]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
    have hs1 : 1 ≤ ‖s‖ := by
      have : 1 < ‖s‖ := lt_of_lt_of_le (by simpa [s] using hσ1) (Complex.re_le_norm s)
      linarith
    rw [show H = fun u : ℝ => G (σ + u * I) from rfl,
      iteratedDeriv_comp_vertical_line j hU hGdiff σ t hline, norm_mul, norm_pow, Complex.norm_I,
      one_pow, one_mul]
    have hFa : AnalyticAt ℂ (LSeries a) s := hFdiff.analyticOnNhd hU s hs
    have hZa' : AnalyticAt ℂ (fun z : ℂ => z ^ (-2 : ℤ)) s :=
      DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 0})
        (fun z hz => (differentiableAt_zpow.mpr (Or.inl hz)).differentiableWithinAt)
        (isOpen_ne.mem_nhds (hU0 s hs))
    have hZa : ContDiffAt ℂ j (fun z : ℂ => z ^ (-2 : ℤ)) s := hZa'.contDiffAt
    rw [show G = (LSeries a) * (fun z : ℂ => z ^ (-2 : ℤ)) from rfl,
      iteratedDeriv_mul hFa.contDiffAt hZa]
    calc ‖∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * iteratedDeriv i (LSeries a) s *
          iteratedDeriv (j - i) (fun z : ℂ => z ^ (-2 : ℤ)) s‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (M * Real.log (Q * (|t| + 3)) ^ K) * ((j - i + 1).factorial / ‖s‖ ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hi' := Finset.mem_range.mp hi
          have hML : 0 ≤ M * Real.log (Q * (|t| + 3)) ^ K := by
            have : 0 ≤ Real.log (Q * (|t| + 3)) :=
              Real.log_nonneg (by nlinarith [abs_nonneg t])
            positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hder i (by omega) t) (Nat.cast_nonneg _))
            (norm_iteratedDeriv_zpow_neg_two_le (j - i) hs1) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hML)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (j - i + 1).factorial) *
            (M * Real.log (Q * (|t| + 3)) ^ K / ‖s‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ((k + 1).factorial * 2 ^ k) *
            (M * (CL * Real.log (3 * Q) ^ K * (1 + |t|) ^ (1 / 2 : ℝ)) / ‖s‖ ^ 2) := by
          have hML : 0 ≤ M * Real.log (Q * (|t| + 3)) ^ K / ‖s‖ ^ 2 := by
            have : 0 ≤ Real.log (Q * (|t| + 3)) :=
              Real.log_nonneg (by nlinarith [abs_nonneg t])
            positivity
          exact mul_le_mul (hB j hj) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlog Q t hQ) hM) (by positivity)) hML (by positivity)
      _ ≤ D * M * Real.log (3 * Q) ^ K * W t := by
          have hW : W t = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by simp [W, Real.norm_eq_abs]
          have hsplit : (1 + |t|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2 ≤ 2 * W t := by
            rw [hW, div_le_iff₀ (by positivity)]
            have h1 : (1 + |t|) ^ (1 / 2 : ℝ) = (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
            rw [h1]
            have h2 : (1 + |t|) ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |t|)).mp hsn
              nlinarith
            have : 0 ≤ (1 + |t|) ^ (-(3 / 2 : ℝ)) := by positivity
            nlinarith
          have : M * (CL * Real.log (3 * Q) ^ K * (1 + |t|) ^ (1 / 2 : ℝ)) / ‖s‖ ^ 2 =
              M * CL * Real.log (3 * Q) ^ K * ((1 + |t|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2) := by ring
          rw [this]
          have hL : 0 ≤ Real.log (3 * Q) ^ K :=
            Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
          calc ((k + 1).factorial * 2 ^ k : ℝ) *
                (M * CL * Real.log (3 * Q) ^ K * ((1 + |t|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2))
              ≤ ((k + 1).factorial * 2 ^ k : ℝ) * (M * CL * Real.log (3 * Q) ^ K * (2 * W t)) := by
                gcongr
            _ ≤ D * M * Real.log (3 * Q) ^ K * W t := by
                simp only [D]
                have : 0 ≤ M * Real.log (3 * Q) ^ K * W t := by positivity
                nlinarith [this]
  -- integrability of the derivatives
  have hHint : ∀ j ≤ k, Integrable (iteratedDeriv j H) := fun j hj =>
    (hWint.const_mul (D * M * Real.log (3 * Q) ^ K)).mono'
      ((hHcd.continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by simpa [mul_assoc] using hHder j hj t)
  -- Perron's formula and integration by parts
  have hsumσ : LSeriesSummable a σ := hsum σ (by simpa using hσ1)
  rw [sum_mul_log_eq_integral hσ0 hsumσ (by linarith)]
  have hint_eq : (∫ t : ℝ, LSeries a (σ + t * I) * (x : ℂ) ^ ((t : ℂ) * I) /
      ((σ : ℂ) + t * I) ^ 2) = ∫ t : ℝ, cexp ((Real.log x : ℂ) * t * I) * H t := by
    congr 1; funext t
    simp only [H, G]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show x ≠ 0 by linarith)),
      ← Complex.ofReal_log (by linarith), zpow_neg, zpow_ofNat]
    ring_nf
  rw [hint_eq]
  have hIBP := norm_integral_exp_mul_I_le k hHcd hHint hlogx
  have hIk : ∫ t, ‖iteratedDeriv k H t‖ ≤ D * M * Real.log (3 * Q) ^ K * ∫ t, W t := by
    rw [← integral_const_mul]
    exact integral_mono (hHint k le_rfl).norm (hWint.const_mul _) fun t => hHder k le_rfl t
  have hxσ : ‖(x : ℂ) ^ (σ : ℂ) / (2 * Real.pi)‖ = x ^ σ / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, hxσ]
  have hWnn : 0 ≤ ∫ t, W t := integral_nonneg fun t => by positivity
  have hxσpos : 0 < x ^ σ := Real.rpow_pos_of_pos (by linarith) _
  have hlogk : 0 < Real.log x ^ k := pow_pos hlogx k
  calc x ^ σ / (2 * Real.pi) * ‖∫ t : ℝ, cexp ((Real.log x : ℂ) * t * I) * H t‖
      ≤ x ^ σ / (2 * Real.pi) *
          ((Real.log x)⁻¹ ^ k * (D * M * Real.log (3 * Q) ^ K * ∫ t, W t)) := by
        gcongr
        exact hIBP.trans (mul_le_mul_of_nonneg_left hIk (by positivity))
    _ = (D * (∫ t, W t) / (2 * Real.pi)) * x ^ σ * M * Real.log (3 * Q) ^ K / Real.log x ^ k := by
        rw [inv_pow]; field_simp
    _ ≤ (D * (∫ t, W t) / (2 * Real.pi) + 1) * x ^ σ * M * Real.log (3 * Q) ^ K /
          Real.log x ^ k := by
        apply div_le_div_of_nonneg_right _ hlogk.le
        have hL : 0 ≤ Real.log (3 * Q) ^ K := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
        have h0 : 0 ≤ x ^ σ * M * Real.log (3 * Q) ^ K := by positivity
        have := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one : D * (∫ t, W t) / (2 * Real.pi) ≤ _) h0
        simpa [mul_assoc] using this

end MathlibExt.NumberTheory.SiegelWalfisz
