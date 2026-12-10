/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.PerronKernel
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perron separation of hyperbolic bilinear sums

The condition $mn \le Y$ in a finite bilinear sum $\sum_{m, n} \alpha_m \beta_n$ is removed with
the truncated Perron formula, at the cost of an integral over $t \in [-T, T]$ of the product of
the two Dirichlet polynomials $\sum_m \alpha_m m^{-c-it}$ and $\sum_n \beta_n n^{-c-it}$, plus an
explicit error. We also bound the integral of the Perron weight $1/|c + it|$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapters 17
and 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open Complex MeasureTheory PerronKernel

/-- For natural numbers `k ≥ 1` and `Y`, the half-integer cut-off `Y + 1/2` exceeds `k` exactly
when `k ≤ Y`. -/
private lemma one_lt_half_ratio_iff {k Y : ℕ} (hk : 1 ≤ k) :
    1 < ((Y : ℝ) + 1 / 2) / k ↔ k ≤ Y := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [one_lt_div hkpos]
  constructor
  · intro h
    by_contra h'
    have : (Y : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : Y + 1 ≤ k)
    linarith
  · intro h
    have : (k : ℝ) ≤ Y := by exact_mod_cast h
    linarith

/-- The ratio `(Y + 1/2)/k` is never `1`. -/
private lemma half_ratio_ne_one {k Y : ℕ} (hk : 1 ≤ k) : ((Y : ℝ) + 1 / 2) / k ≠ 1 := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [Ne, div_eq_one_iff_eq hkpos.ne']
  intro h
  rcases le_or_gt k Y with h' | h'
  · have : (k : ℝ) ≤ Y := by exact_mod_cast h'
    linarith
  · have : (Y : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : Y + 1 ≤ k)
    linarith

/-- The ratio `(Y + 1/2)/k` stays away from `1` on the logarithmic scale. -/
private lemma one_div_le_abs_log_half_ratio {k Y : ℕ} (hk : 1 ≤ k) :
    1 / (3 * (k : ℝ)) ≤ |Real.log (((Y : ℝ) + 1 / 2) / k)| := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hupos : 0 < ((Y : ℝ) + 1 / 2) / k := by positivity
  rcases le_or_gt k Y with h | h
  · have hY : (k : ℝ) ≤ Y := by exact_mod_cast h
    have hvpos : (0:ℝ) < ((k : ℝ) + 1 / 2) / k := by positivity
    have hvu : ((k : ℝ) + 1 / 2) / k ≤ ((Y : ℝ) + 1 / 2) / k := by gcongr
    have hlogv := Real.one_sub_inv_le_log_of_pos hvpos
    have hv : 1 - (((k : ℝ) + 1 / 2) / k)⁻¹ = 1 / (2 * k + 1) := by
      field_simp
      ring
    have h3 : 1 / (3 * (k : ℝ)) ≤ 1 / (2 * k + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hlogpos : 0 ≤ Real.log (((Y : ℝ) + 1 / 2) / k) := by
      apply Real.log_nonneg
      rw [one_le_div hkpos]
      linarith
    rw [abs_of_nonneg hlogpos]
    calc 1 / (3 * (k : ℝ)) ≤ 1 / (2 * k + 1) := h3
      _ = 1 - (((k : ℝ) + 1 / 2) / k)⁻¹ := hv.symm
      _ ≤ Real.log (((k : ℝ) + 1 / 2) / k) := hlogv
      _ ≤ Real.log (((Y : ℝ) + 1 / 2) / k) := Real.log_le_log hvpos hvu
  · have hY : (Y : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : Y + 1 ≤ k)
    have hu : ((Y : ℝ) + 1 / 2) / k ≤ 1 - 1 / (2 * k) := by
      rw [div_le_iff₀ hkpos]
      field_simp
      linarith
    have hlog := Real.log_le_sub_one_of_pos hupos
    have hlogneg : Real.log (((Y : ℝ) + 1 / 2) / k) < 0 := by
      apply Real.log_neg hupos
      rw [div_lt_one hkpos]
      linarith
    rw [abs_of_neg hlogneg]
    have h3 : 1 / (3 * (k : ℝ)) ≤ 1 / (2 * k) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith

/-- For `r > 0`, the complex power `r ^ w` is `exp (log r * w)`. -/
private lemma ofReal_cpow_eq_exp {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ w = Complex.exp (Real.log r * w) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ofReal_log hr.le]

/-- Splitting `(z/(mn))^w = z^w m^(-w) n^(-w)` for positive reals. -/
private lemma ofReal_div_mul_cpow {z : ℝ} (hz : 0 < z) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : ℂ) :
    ((z / ((m : ℝ) * n) : ℝ) : ℂ) ^ w = (z : ℂ) ^ w * (m : ℂ) ^ (-w) * (n : ℂ) ^ (-w) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, show (n : ℂ) = ((n : ℝ) : ℂ) by
    push_cast; rfl, ofReal_cpow_eq_exp (by positivity), ofReal_cpow_eq_exp hz,
    ofReal_cpow_eq_exp hm', ofReal_cpow_eq_exp hn', ← Complex.exp_add, ← Complex.exp_add,
    Real.log_div hz.ne' (by positivity), Real.log_mul hm'.ne' hn'.ne']
  congr 1
  push_cast
  ring

/-- **Size of $n^{-s}$.** For a natural number $n \ge 1$ and real numbers $c \ge 0$ and $t$, the
complex power $n^{-(c+it)}$ has norm $n^{-c} \le 1$. -/
theorem norm_natCast_cpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖(n : ℂ) ^ (-((c : ℂ) + t * I))‖ ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply Real.rpow_le_one_of_one_le_of_nonpos hn'
  simp [hc]

/-- **Perron separation of a hyperbolic bilinear sum.** Let $x \ge 2$ be a natural number, let
$I$ and $J$ be finite sets of natural numbers in $[1, x]$, let $\alpha_m, \beta_n$ be complex
numbers and let $Y \le x$ be a natural number. Let $c > 0$ with $c \log x \le 1$, let $T > 0$ and
write $s = c + it$. Then
$$\Bigl|\sum_{\substack{m \in I,\ n \in J \ mn \le Y}} \alpha_m \beta_n\Bigr|
\le \frac{e^2}{2\pi} \int_{-T}^{T} \Bigl|\sum_{m \in I} \alpha_m m^{-s}\Bigr|
\Bigl|\sum_{n \in J} \beta_n n^{-s}\Bigr| \frac{dt}{|s|}
+ \frac{3 e^2 x^2}{\pi T} \sum_{m \in I} |\alpha_m| \sum_{n \in J} |\beta_n|.$$
The condition $mn \le Y$ is detected by the truncated Perron formula applied to
$(Y + \tfrac12)/(mn)$, which stays at logarithmic distance at least $1/(3x^2)$ from $1$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 17 (the
truncated Perron formula) and Chapter 28 (its use for the bilinear sums). -/
theorem norm_bilinear_sum_le_perron {x : ℕ} (hx : 2 ≤ x) (I J : Finset ℕ)
    (hI : ∀ m ∈ I, 1 ≤ m ∧ m ≤ x) (hJ : ∀ n ∈ J, 1 ≤ n ∧ n ≤ x)
    (α β : ℕ → ℂ) {Y : ℕ} (hY : Y ≤ x) {c T : ℝ} (hc : 0 < c) (hcx : c * Real.log x ≤ 1)
    (hT : 0 < T) :
    ‖∑ m ∈ I, ∑ n ∈ J, if m * n ≤ Y then α m * β n else 0‖ ≤
      Real.exp 2 / (2 * Real.pi) * (∫ t in (-T)..T,
        ‖∑ m ∈ I, α m * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ *
        ‖∑ n ∈ J, β n * (n : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ /
        ‖(c : ℂ) + t * Complex.I‖) +
      3 * Real.exp 2 * (x : ℝ) ^ 2 / (Real.pi * T) *
        ((∑ m ∈ I, ‖α m‖) * ∑ n ∈ J, ‖β n‖) := by
  set z : ℝ := (Y : ℝ) + 1 / 2 with hz
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hzpos : 0 < z := by positivity
  have hzx : z ≤ (x : ℝ) ^ 2 := by
    have : (Y : ℝ) ≤ x := by exact_mod_cast hY
    nlinarith
  have hlogz : Real.log z * c ≤ 2 := by
    have h1 : Real.log z ≤ 2 * Real.log x := by
      have h2 : Real.log ((x : ℝ) ^ 2) = 2 * Real.log x := by
        rw [Real.log_pow]; norm_num
      rw [← h2]
      exact Real.log_le_log hzpos hzx
    nlinarith
  set s : ℝ → ℂ := fun t => (c : ℂ) + t * Complex.I with hs
  have hsne : ∀ t, s t ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp [hs] at this
    linarith
  set K : ℝ := 3 * Real.exp 2 * (x : ℝ) ^ 2 / (Real.pi * T) with hK
  -- the Perron error for each pair
  set E : ℕ → ℕ → ℂ := fun m n => perronKernel (z / (m * n)) c T -
    (if 1 < z / (m * n) then 1 else 0) with hE
  have hEb : ∀ m ∈ I, ∀ n ∈ J, ‖E m n‖ ≤ K := by
    intro m hm n hn
    obtain ⟨hm1, hmx⟩ := hI m hm
    obtain ⟨hn1, hnx⟩ := hJ n hn
    have hk1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hkx : ((m * n : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul hmx hnx
    have hk1' : (1:ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hk1
    have hzk : z / (m * n) = ((Y : ℝ) + 1 / 2) / ((m * n : ℕ) : ℝ) := by push_cast; rfl
    have hupos : 0 < z / (m * n) := by rw [hzk]; positivity
    have hune : z / (m * n) ≠ 1 := by rw [hzk]; exact half_ratio_ne_one hk1
    have hpb := perron_bound hupos hune hc hT
    have hlog : 1 / (3 * (x : ℝ) ^ 2) ≤ |Real.log (z / (m * n))| := by
      rw [hzk]
      refine le_trans ?_ (one_div_le_abs_log_half_ratio hk1)
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have hexp : Real.exp (Real.log (z / (m * n)) * c) ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      have : Real.log (z / (m * n)) ≤ Real.log z := by
        apply Real.log_le_log hupos
        rw [hzk]
        exact div_le_self (by positivity) hk1'
      nlinarith
    calc ‖E m n‖ ≤ _ := hpb
      _ ≤ Real.exp 2 / (1 / (3 * (x : ℝ) ^ 2)) / T / Real.pi := by gcongr
      _ = K := by rw [hK]; field_simp
  -- split each summand into the Perron kernel and its error
  have hsplit : ∀ m ∈ I, ∀ n ∈ J, (if m * n ≤ Y then α m * β n else 0) =
      α m * β n * perronKernel (z / (m * n)) c T - α m * β n * E m n := by
    intro m hm n hn
    have hk1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr
      (by have := (hI m hm).1; have := (hJ n hn).1; positivity)
    have hzk : z / (m * n) = ((Y : ℝ) + 1 / 2) / ((m * n : ℕ) : ℝ) := by push_cast; rfl
    have hiff : 1 < z / (m * n) ↔ m * n ≤ Y := by rw [hzk]; exact one_lt_half_ratio_iff hk1
    by_cases h : m * n ≤ Y
    · simp only [hE, h, hiff.mpr h, ite_true]; ring
    · simp only [hE, h, mt hiff.mp h, ite_false]; ring
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hsplit m hm n hn]
  simp only [Finset.sum_sub_distrib]
  -- the main term as one integral
  set A : ℝ → ℂ := fun t => ∑ m ∈ I, α m * (m : ℂ) ^ (-s t) with hA
  set B : ℝ → ℂ := fun t => ∑ n ∈ J, β n * (n : ℂ) ^ (-s t) with hB
  set F : ℕ → ℕ → ℝ → ℂ := fun m n t =>
    α m * β n * (((z / (m * n) : ℝ) : ℂ) ^ s t / s t) with hF
  have hFc : ∀ m ∈ I, ∀ n ∈ J, Continuous (F m n) := by
    intro m hm n hn
    have h1 := (hI m hm).1
    have h2 := (hJ n hn).1
    have hpos : 0 < z / (m * n) := by
      have : (0:ℝ) < m := by exact_mod_cast h1
      have : (0:ℝ) < n := by exact_mod_cast h2
      positivity
    exact continuous_const.mul (continuous_perronKernel_integrand hpos hc.ne')
  have hmain : ∑ m ∈ I, ∑ n ∈ J, α m * β n * perronKernel (z / (m * n)) c T =
      (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (z : ℂ) ^ s t / s t * (A t * B t) := by
    have hpt : ∀ t, ∑ m ∈ I, ∑ n ∈ J, F m n t = (z : ℂ) ^ s t / s t * (A t * B t) := by
      intro t
      rw [hA, hB]
      simp only
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hF]
      simp only
      rw [ofReal_div_mul_cpow hzpos (hI m hm).1 (hJ n hn).1]
      ring
    simp_rw [← hpt]
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [hF, perronKernel]
        simp only
        rw [intervalIntegral.integral_const_mul]
        ring
      · exact fun n hn => (hFc m hm n hn).intervalIntegrable _ _
    · exact fun m hm => (continuous_finsetSum _ fun n hn => hFc m hm n hn).intervalIntegrable _ _
  rw [hmain]
  -- bound the main term
  have hAc : Continuous A := by
    refine continuous_finsetSum _ fun m hm => continuous_const.mul ?_
    have : (m : ℂ) ≠ 0 := by exact_mod_cast (by have := (hI m hm).1; omega : m ≠ 0)
    exact Continuous.const_cpow (by fun_prop) (Or.inl this)
  have hBc : Continuous B := by
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (by have := (hJ n hn).1; omega : n ≠ 0)
    exact Continuous.const_cpow (by fun_prop) (Or.inl this)
  have hsc : Continuous s := by fun_prop
  have hGc : Continuous fun t => (z : ℂ) ^ s t / s t * (A t * B t) :=
    ((hsc.const_cpow (Or.inl (by exact_mod_cast hzpos.ne'))).div hsc hsne).mul (hAc.mul hBc)
  have hHc : Continuous fun t => ‖A t‖ * ‖B t‖ / ‖s t‖ :=
    ((continuous_norm.comp hAc).mul (continuous_norm.comp hBc)).div (continuous_norm.comp hsc)
      fun t => norm_ne_zero_iff.mpr (hsne t)
  have hmainb : ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, (z : ℂ) ^ s t / s t * (A t * B t)‖ ≤
      Real.exp 2 / (2 * Real.pi) * ∫ t in (-T)..T, ‖A t‖ * ‖B t‖ / ‖s t‖ := by
    have hnorm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [norm_mul, hnorm, div_eq_mul_one_div (Real.exp 2), mul_comm (Real.exp 2), mul_assoc]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hGc.norm.intervalIntegrable _ _)
      ((continuous_const.mul hHc).intervalIntegrable _ _) fun t _ => ?_
    have hzs : ‖(z : ℂ) ^ s t‖ ≤ Real.exp 2 := by
      rw [norm_cpow_eq_rpow_re_of_pos hzpos, Real.rpow_def_of_pos hzpos]
      simpa [hs] using hlogz
    rw [norm_mul, norm_div, norm_mul]
    have := norm_nonneg (s t)
    calc ‖(z : ℂ) ^ s t‖ / ‖s t‖ * (‖A t‖ * ‖B t‖)
        = ‖(z : ℂ) ^ s t‖ * (‖A t‖ * ‖B t‖ / ‖s t‖) := by ring
      _ ≤ Real.exp 2 * (‖A t‖ * ‖B t‖ / ‖s t‖) := by gcongr
  -- bound the error term
  have herrb : ‖∑ m ∈ I, ∑ n ∈ J, α m * β n * E m n‖ ≤
      K * ((∑ m ∈ I, ‖α m‖) * ∑ n ∈ J, ‖β n‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul, norm_mul]
    have := hEb m hm n hn
    calc ‖α m‖ * ‖β n‖ * ‖E m n‖ ≤ ‖α m‖ * ‖β n‖ * K := by gcongr
      _ = K * (‖α m‖ * ‖β n‖) := by ring
  exact (norm_sub_le _ _).trans (add_le_add hmainb herrb)

/-- **The Perron weight integral.** For real numbers $c > 0$ and $T \ge 0$,
$$\int_{-T}^{T} \frac{dt}{|c + it|} = 2 \operatorname{arsinh}(T/c)
\le 2 \log\Bigl(\frac{2T}{c} + 1\Bigr).$$

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28. -/
theorem integral_one_div_norm_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, 1 / ‖(c : ℂ) + t * Complex.I‖ ≤ 2 * Real.log (2 * T / c + 1) := by
  have hnorm : ∀ t : ℝ, ‖(c : ℂ) + t * Complex.I‖ = c * √(1 + (t / c) ^ 2) := by
    intro t
    rw [Complex.norm_add_mul_I]
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    congr 1
    field_simp
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => Real.arsinh (t / c))
      (1 / ‖(c : ℂ) + t * Complex.I‖) t := by
    intro t
    have h := (Real.hasDerivAt_arsinh (t / c)).comp t ((hasDerivAt_id t).div_const c)
    simp only [Function.comp_def, id] at h
    convert h using 1
    rw [hnorm]
    field_simp
  have hcont : Continuous fun t : ℝ => 1 / ‖(c : ℂ) + t * Complex.I‖ := by
    have hne : ∀ t : ℝ, ‖(c : ℂ) + t * Complex.I‖ ≠ 0 := fun t => by
      have : 0 < √(1 + (t / c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [hnorm]
      positivity
    exact continuous_const.div (by fun_prop) hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _), neg_div, Real.arsinh_neg, sub_neg_eq_add, ← two_mul]
  gcongr
  rw [Real.arsinh]
  have h0 : 0 ≤ T / c := by positivity
  have hsq : √(1 + (T / c) ^ 2) ≤ 1 + T / c := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  apply Real.log_le_log (by positivity)
  rw [mul_div_assoc]
  linarith

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
