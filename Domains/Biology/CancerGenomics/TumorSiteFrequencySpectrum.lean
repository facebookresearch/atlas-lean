/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact expected site frequency spectra of birth–death tumours: the analytic part

A tumour starts from one cell; every cell divides at rate `r₀` and dies at rate `d₀`, with
`0 ≤ d₀ < r₀`. Its net growth rate is `λ₀ = r₀ - d₀`, its extinction probability `p₀ = d₀ / r₀`
and its survival probability `q₀ = 1 - p₀ = λ₀ / r₀`. A surviving tumour has expected size `N` at
the time `t_N = log (q₀ N + p₀) / λ₀`, and the skeleton of cells with an infinite line of descent
has expected size `N` at the time `t̃_N = log N / λ₀`.

The expected site frequency spectra of Gunnarsson, Leder and Foo are, for `N, j ≥ 1`,
`(w / q₀) N ∫₀^{1-1/N} (1 - y) y^{j-1} dy` for the skeleton at `t̃_N` (eq. (12)) and
`w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p₀ y) dy` for the whole tumour at `t_N` (eq. (20)), where
`w` is the mean number of new mutations per division. This file proves the analytic facts about
these expressions:

* `skeletonSpectrumIntegral_eq`: the closed form of eq. (12),
  `∫₀^{1-1/N} (1 - y) y^{j-1} dy = (1 - 1/N)^j (1 / (j (j+1)) + (1/N) (1 / (j+1)))`;
* `integral_eq_transitionSeries`, `tendsto_totalSpectrumIntegral`: as `N → ∞` the integral of
  eq. (20) tends to `∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1))` (eq. (21));
* `isEquivalent_transitionSeries_atTop`, `isEquivalent_transitionSeries_nhdsLT_one`: the
  transition between power laws (eqs. (24), (25)): the series is asymptotic to
  `(1 / q₀) / (j (j+1))` as `j → ∞`, and to `1 / j` as `p₀ → 1`;
* the link with Kendall's law of the linear birth–death process
  (`MathlibExt.Probability.LinearBirthDeath`): its extinction probability tends to `p₀`, its
  survival probability is `q₀ e^{λ₀ t} / (e^{λ₀ t} - p₀)` (eq. (44)), and the conditional mean
  size of a surviving tumour is `(e^{λ₀ t} - p₀) / q₀` (eq. (17)), equal to `N` at `t_N`.

The stochastic statements themselves are in
`WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Sections 2–4, Propositions 1–2 and
Appendices A, B and F. <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open Real Filter Topology Asymptotics Set

namespace Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-- Parameters of a supercritical binary birth–death tumour: every cell divides into two at rate
`divisionRate = r₀` and dies at rate `deathRate = d₀`, per unit time, with `0 ≤ d₀ < r₀`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
structure BirthDeathParams where
  /-- The division rate `r₀` of a tumour cell. -/
  divisionRate : ℝ
  /-- The death rate `d₀` of a tumour cell. -/
  deathRate : ℝ
  deathRate_nonneg : 0 ≤ deathRate
  deathRate_lt_divisionRate : deathRate < divisionRate

namespace BirthDeathParams

variable (P : BirthDeathParams)

/-- The net growth rate `λ₀ = r₀ - d₀` of the tumour.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
def netGrowthRate : ℝ := P.divisionRate - P.deathRate

/-- The extinction probability `p₀ = d₀ / r₀` of a tumour, or of any clone, started from one cell
(eq. (1)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1, eq. (1). -/
noncomputable def extinctionProb : ℝ := P.deathRate / P.divisionRate

/-- The survival probability `q₀ = 1 - p₀` of a tumour, or of any clone, started from one cell
(eq. (2); `survivalProb_eq` shows `q₀ = λ₀ / r₀`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1, eq. (2). -/
noncomputable def survivalProb : ℝ := 1 - P.extinctionProb

/-- The fixed time `t_N = log (q₀ N + p₀) / λ₀` at which a surviving tumour has expected size `N`
(eq. (18); `fixedTime_spec` shows `(e^{λ₀ t_N} - p₀) / q₀ = N` for `N ≥ 1`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (18). -/
noncomputable def fixedTime (N : ℕ) : ℝ :=
  Real.log (P.survivalProb * N + P.extinctionProb) / P.netGrowthRate

/-- The fixed time `t̃_N = log N / λ₀` at which the skeleton of a tumour conditioned on survival
has expected size `N` (eq. (10); `skeletonFixedTime_spec` shows `e^{λ₀ t̃_N} = N` for `N ≥ 1`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 3.2, eq. (10). -/
noncomputable def skeletonFixedTime (N : ℕ) : ℝ := Real.log N / P.netGrowthRate

/-- The division rate is positive: `0 < r₀`. -/
theorem divisionRate_pos : 0 < P.divisionRate :=
  P.deathRate_nonneg.trans_lt P.deathRate_lt_divisionRate

/-- The net growth rate is positive: `0 < λ₀`. -/
theorem netGrowthRate_pos : 0 < P.netGrowthRate :=
  sub_pos.2 P.deathRate_lt_divisionRate

/-- The extinction probability lies in `[0, 1)`: `0 ≤ p₀ < 1`. -/
theorem extinctionProb_mem_Ico : P.extinctionProb ∈ Ico 0 1 :=
  ⟨div_nonneg P.deathRate_nonneg P.divisionRate_pos.le,
    (div_lt_one P.divisionRate_pos).2 P.deathRate_lt_divisionRate⟩

/-- The survival probability lies in `(0, 1]`: `0 < q₀ ≤ 1`. -/
theorem survivalProb_mem_Ioc : P.survivalProb ∈ Ioc 0 1 := by
  have h := P.extinctionProb_mem_Ico
  exact ⟨by unfold survivalProb; linarith [h.2], by unfold survivalProb; linarith [h.1]⟩

/-- The survival probability is `q₀ = λ₀ / r₀` (eq. (2)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1, eq. (2). -/
theorem survivalProb_eq : P.survivalProb = P.netGrowthRate / P.divisionRate := by
  have := P.divisionRate_pos.ne'
  unfold survivalProb extinctionProb netGrowthRate
  field_simp

/-- At `t̃_N = log N / λ₀`, the expected skeleton size `e^{λ₀ t}` is `N`, for every `N ≥ 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 3.2, eq. (10). -/
theorem skeletonFixedTime_spec {N : ℕ} (hN : 1 ≤ N) :
    exp (P.netGrowthRate * P.skeletonFixedTime N) = N := by
  have hl := P.netGrowthRate_pos.ne'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [skeletonFixedTime, mul_div_cancel₀ _ hl, exp_log hN']

/-- At `t_N = log (q₀ N + p₀) / λ₀`, the expected size `(e^{λ₀ t} - p₀) / q₀` of a surviving
tumour (eq. (17)) is `N`, for every `N ≥ 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eqs. (17)–(18). -/
theorem fixedTime_spec {N : ℕ} (hN : 1 ≤ N) :
    (exp (P.netGrowthRate * P.fixedTime N) - P.extinctionProb) / P.survivalProb = N := by
  have hl := P.netGrowthRate_pos.ne'
  have hq := P.survivalProb_mem_Ioc
  have hp := P.extinctionProb_mem_Ico
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < P.survivalProb * N + P.extinctionProb := by
    have : P.survivalProb ≤ P.survivalProb * N := le_mul_of_one_le_right hq.1.le hN'
    linarith [hq.1, hp.1]
  rw [fixedTime, mul_div_cancel₀ _ hl, exp_log hpos, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hq.1.ne']

/-- Kendall's extinction probability `P(Z₀(t) = 0)` of the linear birth–death process with
division rate `r₀` and death rate `d₀` tends to `p₀ = d₀ / r₀` as `t → ∞`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1, eq. (1). -/
theorem tendsto_kendall_extinctionProb :
    Tendsto (MathlibExt.Probability.LinearBirthDeath.extinctionProb P.divisionRate P.deathRate)
      atTop (𝓝 P.extinctionProb) :=
  MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt P.deathRate_nonneg
    P.deathRate_lt_divisionRate

/-- For `t ≥ 0`, Kendall's survival probability of a tumour started from one cell is
`P(Z₀(t) > 0) = 1 - P(Z₀(t) = 0) = q₀ e^{λ₀ t} / (e^{λ₀ t} - p₀)` (eq. (44)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix B, eq. (44). -/
theorem kendall_survival {t : ℝ} (ht : 0 ≤ t) :
    1 - MathlibExt.Probability.LinearBirthDeath.extinctionProb P.divisionRate P.deathRate t =
      P.survivalProb * exp (P.netGrowthRate * t) /
        (exp (P.netGrowthRate * t) - P.extinctionProb) := by
  have hr := P.divisionRate_pos
  have hne : P.divisionRate ≠ P.deathRate := P.deathRate_lt_divisionRate.ne'
  have hE : 1 ≤ exp (P.netGrowthRate * t) :=
    one_le_exp (mul_nonneg P.netGrowthRate_pos.le ht)
  have hp := P.extinctionProb_mem_Ico
  have h1 : exp (P.netGrowthRate * t) - P.extinctionProb ≠ 0 := by linarith [hp.2]
  have h2 : P.divisionRate * exp (P.netGrowthRate * t) - P.deathRate ≠ 0 := by
    have := P.deathRate_lt_divisionRate
    nlinarith
  simp only [MathlibExt.Probability.LinearBirthDeath.extinctionProb, hne, ↓reduceIte]
  unfold survivalProb extinctionProb netGrowthRate at *
  have hr0 := hr.ne'
  have h3 : exp ((P.divisionRate - P.deathRate) * t) - P.deathRate / P.divisionRate =
      (P.divisionRate * exp ((P.divisionRate - P.deathRate) * t) - P.deathRate) /
        P.divisionRate := by
    field_simp
  rw [h3, one_sub_div h2]
  field_simp
  ring

/-- For `t ≥ 0`, the conditional mean size of a tumour that survives to time `t`, computed from
Kendall's law `pₙ(t) = P(Z₀(t) = n)`, is `∑ₙ n pₙ(t) / (1 - p₀(t)) = (e^{λ₀ t} - p₀) / q₀`
(eq. (17)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (17). -/
theorem hasSum_kendall_conditionalMean {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ n * MathlibExt.Probability.LinearBirthDeath.prob P.divisionRate
        P.deathRate t n /
        (1 - MathlibExt.Probability.LinearBirthDeath.prob P.divisionRate P.deathRate t 0))
      ((exp (P.netGrowthRate * t) - P.extinctionProb) / P.survivalProb) := by
  have h := (MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob P.divisionRate_pos.le
    P.deathRate_nonneg ht).div_const
    (1 - MathlibExt.Probability.LinearBirthDeath.prob P.divisionRate P.deathRate t 0)
  convert h using 1
  have hE : 1 ≤ exp (P.netGrowthRate * t) :=
    one_le_exp (mul_nonneg P.netGrowthRate_pos.le ht)
  have hp := P.extinctionProb_mem_Ico
  have hq := P.survivalProb_mem_Ioc
  have h1 : exp (P.netGrowthRate * t) - P.extinctionProb ≠ 0 := by linarith [hp.2]
  have hE0 : exp (P.netGrowthRate * t) ≠ 0 := (exp_pos _).ne'
  change _ = _ / (1 - MathlibExt.Probability.LinearBirthDeath.extinctionProb _ _ t)
  rw [P.kendall_survival ht]
  unfold netGrowthRate at *
  field_simp

/-- At `t = t_N` with `N ≥ 1`, the conditional mean size of a surviving tumour computed from
Kendall's law is `∑ₙ n pₙ(t_N) / (1 - p₀(t_N)) = N`: `t_N` is the time at which a surviving tumour
has expected size `N` (eqs. (17)–(18)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eqs. (17)–(18). -/
theorem hasSum_kendall_conditionalMean_fixedTime {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ ↦ n * MathlibExt.Probability.LinearBirthDeath.prob P.divisionRate
        P.deathRate (P.fixedTime N) n /
        (1 - MathlibExt.Probability.LinearBirthDeath.prob P.divisionRate P.deathRate
          (P.fixedTime N) 0)) N := by
  have ht : 0 ≤ P.fixedTime N := by
    have hq := P.survivalProb_mem_Ioc
    have hp := P.extinctionProb_mem_Ico
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : 1 ≤ P.survivalProb * N + P.extinctionProb := by
      have : P.survivalProb ≤ P.survivalProb * N := le_mul_of_one_le_right hq.1.le hN'
      unfold survivalProb at *
      linarith
    exact div_nonneg (Real.log_nonneg this) P.netGrowthRate_pos.le
  simpa [P.fixedTime_spec hN] using P.hasSum_kendall_conditionalMean ht

end BirthDeathParams

/-- The integral `∫₀^{1-1/N} (1 - y) y^{j-1} dy` of the expected skeleton spectrum (eq. (12)),
with the natural-number exponent `j - 1` (so `j = 0` gives the exponent `0`) and Lean's `1/0 = 0`
(so `N = 0` gives the upper limit `1`). The source takes `N, j ≥ 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (12). -/
noncomputable def skeletonSpectrumIntegral (N j : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..(1 - 1 / (N : ℝ)), (1 - y) * y ^ (j - 1)

/-- The integral `∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p y) dy` of the expected fixed-time spectrum of
the whole tumour (eq. (20)), with the natural-number exponent `j - 1` and Lean's `1/0 = 0`. The
source takes `N, j ≥ 1` and `p = p₀ ∈ [0, 1)`, for which the integrand is continuous on `[0, 1]`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eq. (20). -/
noncomputable def totalSpectrumIntegral (p : ℝ) (N j : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..(1 - 1 / (N : ℝ)), (1 - y) * y ^ (j - 1) / (1 - p * y)

/-- The series `∑_{k ≥ 0} p^k / ((j+k) (j+k+1))` of the asymptotic fixed-time spectrum (eq. (21)),
a `tsum` (so `0` when it does not converge). For `0 ≤ p < 1` and `j ≥ 1` it converges and equals
`∫₀¹ (1 - y) y^{j-1} / (1 - p y) dy` (`integral_eq_transitionSeries`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eq. (21). -/
noncomputable def transitionSeries (p : ℝ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, p ^ k / (((j : ℝ) + k) * ((j : ℝ) + k + 1))

/-- For every real `a` and natural `n`,
`∫₀^a (1 - y) y^n dy = a^{n+1} / (n+1) - a^{n+2} / (n+2)`. -/
theorem integral_one_sub_mul_pow (a : ℝ) (n : ℕ) :
    ∫ y in (0 : ℝ)..a, (1 - y) * y ^ n = a ^ (n + 1) / (n + 1) - a ^ (n + 2) / (n + 2) := by
  have h : (fun y : ℝ ↦ (1 - y) * y ^ n) = fun y ↦ y ^ n - y ^ (n + 1) := by
    funext y
    ring
  rw [h, intervalIntegral.integral_sub ((continuous_pow n).intervalIntegrable _ _)
    ((continuous_pow (n + 1)).intervalIntegrable _ _), integral_pow, integral_pow]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  push_cast
  ring

/-- **The closed form of the expected skeleton spectrum** (eq. (12)). For every natural `N` and
every `j ≥ 1`,
`∫₀^{1-1/N} (1 - y) y^{j-1} dy = (1 - 1/N)^j (1 / (j (j+1)) + (1/N) (1 / (j+1)))`.
(The source takes `N ≥ 1`; at `N = 0`, Lean's `1/0 = 0` makes both sides `1 / (j (j+1))`.)

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (12). -/
theorem skeletonSpectrumIntegral_eq (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    skeletonSpectrumIntegral N j =
      (1 - 1 / (N : ℝ)) ^ j * (1 / ((j : ℝ) * (j + 1)) + 1 / (N : ℝ) * (1 / ((j : ℝ) + 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [skeletonSpectrumIntegral, Nat.add_sub_cancel, integral_one_sub_mul_pow]
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For every `j ≥ 1`, `∫₀^{1-1/N} (1 - y) y^{j-1} dy → 1 / (j (j+1))` as `N → ∞` (eq. (13)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 1(1), eq. (13). -/
theorem tendsto_skeletonSpectrumIntegral {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun N : ℕ ↦ skeletonSpectrumIntegral N j) atTop (𝓝 (1 / ((j : ℝ) * (j + 1)))) := by
  simp_rw [skeletonSpectrumIntegral_eq _ hj]
  have h0 : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow j).mul
    ((tendsto_const_nhds (x := 1 / ((j : ℝ) * (j + 1)))).add
      (h0.mul (tendsto_const_nhds (x := 1 / ((j : ℝ) + 1)))))
  simpa using this

/-- With `p = 0` (no cell death) the integrand of eq. (20) is that of eq. (12):
`∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - 0 · y) dy = ∫₀^{1-1/N} (1 - y) y^{j-1} dy`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Sections 3 and 4.1. -/
theorem totalSpectrumIntegral_zero (N j : ℕ) :
    totalSpectrumIntegral 0 N j = skeletonSpectrumIntegral N j := by
  simp [totalSpectrumIntegral, skeletonSpectrumIntegral]

/-- The integrand `(1 - y) y^{j-1} / (1 - p y)` is continuous on `[0, 1]` for `0 ≤ p < 1`. -/
private lemma continuousOn_integrand {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) :
    ContinuousOn (fun y : ℝ ↦ (1 - y) * y ^ (j - 1) / (1 - p * y)) (Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  have : p * y ≤ p := mul_le_of_le_one_right hp0 hy.2
  linarith

/-- For `0 ≤ p < 1` and `j ≥ 1`, the series `∑_{k ≥ 0} p^k / ((j+k) (j+k+1))` converges to
`∫₀¹ (1 - y) y^{j-1} / (1 - p y) dy`, by expanding `(1 - p y)⁻¹ = ∑_k p^k y^k` and integrating
termwise (proof of eq. (21)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix B, proof of
Proposition 2(1). -/
theorem hasSum_transitionSeries {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ ↦ p ^ k / (((j : ℝ) + k) * ((j : ℝ) + k + 1)))
      (∫ y in (0 : ℝ)..1, (1 - y) * y ^ (j - 1) / (1 - p * y)) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (F := fun (k : ℕ) (y : ℝ) ↦ p ^ k * ((1 - y) * y ^ (j - 1 + k)))
    (f := fun y ↦ (1 - y) * y ^ (j - 1) / (1 - p * y)) (fun k _ ↦ p ^ k)
    (fun k ↦ (by fun_prop : Continuous fun y : ℝ ↦ p ^ k * ((1 - y) * y ^ (j - 1 + k)))
      |>.aestronglyMeasurable)
    (fun k ↦ MeasureTheory.ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hy
      have h1 : 0 ≤ 1 - y := by linarith [hy.2]
      have h2 : (1 - y) * y ^ (j - 1 + k) ≤ 1 := by
        have a : 1 - y ≤ 1 := by linarith [hy.1]
        have b : y ^ (j - 1 + k) ≤ 1 := pow_le_one₀ hy.1.le hy.2
        nlinarith [pow_nonneg hy.1.le (j - 1 + k)]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp0 _) (mul_nonneg h1
        (pow_nonneg hy.1.le _)))]
      exact mul_le_of_le_one_right (pow_nonneg hp0 _) h2)
    (MeasureTheory.ae_of_all _ fun y _ ↦ summable_geometric_of_lt_one hp0 hp1)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hy
      have hpy : p * y < 1 := by nlinarith [hy.1, hy.2]
      have h := (hasSum_geometric_of_lt_one (mul_nonneg hp0 hy.1.le) hpy).mul_left
        ((1 - y) * y ^ (j - 1))
      convert h using 1
      · funext k
        rw [pow_add, mul_pow]
        ring
      · rw [div_eq_mul_inv])
  convert key using 1
  funext k
  rw [intervalIntegral.integral_const_mul, integral_one_sub_mul_pow]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_pow]
  push_cast
  have h1 : (n : ℝ) + 1 + k ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 + k + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + k + 1 ≠ 0 := by positivity
  have h4 : (n : ℝ) + k + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- For `0 ≤ p < 1` and `j ≥ 1`,
`∫₀¹ (1 - y) y^{j-1} / (1 - p y) dy = ∑_{k ≥ 0} p^k / ((j+k) (j+k+1))` (eq. (21)).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eq. (21). -/
theorem integral_eq_transitionSeries {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ} (hj : 1 ≤ j) :
    ∫ y in (0 : ℝ)..1, (1 - y) * y ^ (j - 1) / (1 - p * y) = transitionSeries p j :=
  (hasSum_transitionSeries hp0 hp1 hj).tsum_eq.symm

/-- For `0 ≤ p < 1` and `j ≥ 1`, the series is positive: `0 < ∑_{k ≥ 0} p^k / ((j+k) (j+k+1))`. -/
theorem transitionSeries_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ} (hj : 1 ≤ j) :
    0 < transitionSeries p j := by
  have h := hasSum_transitionSeries hp0 hp1 hj
  rw [transitionSeries, h.tsum_eq]
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  refine lt_of_lt_of_le ?_ (le_hasSum h 0 fun k _ ↦ by positivity)
  simp only [pow_zero, Nat.cast_zero, add_zero]
  positivity

/-- **The limit of the fixed-time spectrum integral** (eq. (21)). For `0 ≤ p < 1` and `j ≥ 1`,
`∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p y) dy → ∑_{k ≥ 0} p^k / ((j+k) (j+k+1))` as `N → ∞`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eq. (21). -/
theorem tendsto_totalSpectrumIntegral {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun N : ℕ ↦ totalSpectrumIntegral p N j) atTop (𝓝 (transitionSeries p j)) := by
  have hc := continuousOn_integrand hp0 hp1 j
  have hint : MeasureTheory.IntegrableOn (fun y : ℝ ↦ (1 - y) * y ^ (j - 1) / (1 - p * y))
      (uIcc 0 1) MeasureTheory.volume := by
    rw [uIcc_of_le zero_le_one]
    exact hc.integrableOn_compact isCompact_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (𝓝[uIcc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N ↦ ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    · rw [uIcc_of_le zero_le_one]
      rcases N.eq_zero_or_pos with rfl | hN
      · simp
      · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
        constructor
        · have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hN'
          linarith
        · have : 0 ≤ 1 / (N : ℝ) := by positivity
          linarith
  rw [← integral_eq_transitionSeries hp0 hp1 hj]
  exact ((hprim 1 right_mem_uIcc).tendsto).comp hlim

/-- **The asymptotic fixed-time spectrum** (eq. (21)). For `0 ≤ p < 1`, `j ≥ 1` and every real
`w`, `w N ∫₀^{1-1/N} (1 - y) y^{j-1} / (1 - p y) dy ∼ w N ∑_{k ≥ 0} p^k / ((j+k) (j+k+1))` as
`N → ∞` (asymptotic equivalence `~[atTop]`; for `w ≠ 0` the ratio tends to `1`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Proposition 2(1), eq. (21). -/
theorem isEquivalent_totalSpectrum (w : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ}
    (hj : 1 ≤ j) :
    (fun N : ℕ ↦ w * N * totalSpectrumIntegral p N j) ~[atTop]
      fun N : ℕ ↦ w * N * transitionSeries p j := by
  have h := (isEquivalent_const_iff_tendsto (transitionSeries_pos hp0 hp1 hj).ne').2
    (tendsto_totalSpectrumIntegral hp0 hp1 hj)
  exact (IsEquivalent.refl (u := fun N : ℕ ↦ w * (N : ℝ))).mul h

/-- For `j ≥ 1`, `∑_{k ≥ 0} 1 / ((j+k) (j+k+1)) = 1 / j` (a telescoping sum). -/
theorem hasSum_one_div_mul_add_one {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun k : ℕ ↦ 1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1))) (1 / j) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, 1 / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) =
      1 / j - 1 / ((j : ℝ) + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have : (0 : ℝ) < j + n := by positivity
      field_simp
      ring
  simp_rw [hsum]
  have h : Tendsto (fun n : ℕ ↦ (j : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := 1 / (j : ℝ))).sub (tendsto_inv_atTop_zero.comp h)

/-- For `0 ≤ p < 1`, `j (j+1) ∑_{k ≥ 0} p^k / ((j+k) (j+k+1)) → 1 / (1 - p)` as `j → ∞`
(proof of eq. (24), by dominated convergence with the bound `p^k`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix F. -/
theorem tendsto_mul_transitionSeries_atTop {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun j : ℕ ↦ ((j : ℝ) * (j + 1)) * transitionSeries p j) atTop (𝓝 (1 - p)⁻¹) := by
  have hrw : (fun j : ℕ ↦ ((j : ℝ) * (j + 1)) * transitionSeries p j) =
      fun j : ℕ ↦
        ∑' k : ℕ, ((j : ℝ) * (j + 1)) * (p ^ k / (((j : ℝ) + k) * ((j : ℝ) + k + 1))) := by
    funext j
    rw [transitionSeries, tsum_mul_left]
  rw [hrw, ← tsum_geometric_of_lt_one hp0 hp1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ p ^ k)
    (summable_geometric_of_lt_one hp0 hp1) (fun k ↦ ?_) (Eventually.of_forall fun j k ↦ ?_)
  · have h1 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (k : ℝ)
    have h2 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) / ((j : ℝ) + 1 + k)) atTop (𝓝 1) := by
      have := h1.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    have := (h1.mul h2).const_mul (p ^ k)
    rw [mul_one, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h3 : (0 : ℝ) < j + k := by positivity
    field_simp
    ring
  · have hd : (0 : ℝ) ≤ ((j : ℝ) + k) * ((j : ℝ) + k + 1) := by positivity
    have hle : (j : ℝ) * (j + 1) ≤ ((j : ℝ) + k) * ((j : ℝ) + k + 1) := by
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), mul_div_left_comm]
    refine mul_le_of_le_one_right (pow_nonneg hp0 _) ?_
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact zero_le_one
    · exact (div_le_one h).2 hle

/-- **The high-frequency power law** (eq. (24)). For `0 ≤ p < 1` and real `w, N`,
`w N ∑_{k ≥ 0} p^k / ((j+k) (j+k+1)) ∼ (w / (1 - p)) N (1 / (j (j+1)))` as `j → ∞`: with
`p = p₀`, the large-`N` fixed-time spectrum follows the skeleton's `1/j²` law with effective
mutation rate `w / q₀`. (The source states it for `0 < p₀ < 1`.)

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.2, eq. (24), and
Appendix F. -/
theorem isEquivalent_transitionSeries_atTop (w N : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (fun j : ℕ ↦ w * N * transitionSeries p j) ~[atTop]
      fun j : ℕ ↦ w / (1 - p) * N * (1 / ((j : ℝ) * (j + 1))) := by
  have hq : 0 < 1 - p := by linarith
  have h : (fun j : ℕ ↦ transitionSeries p j) ~[atTop]
      fun j : ℕ ↦ (1 - p)⁻¹ * (1 / ((j : ℝ) * (j + 1))) := by
    refine isEquivalent_of_tendsto_one ?_
    have := (tendsto_mul_transitionSeries_atTop hp0 hp1).const_mul (1 - p)
    rw [mul_inv_cancel₀ hq.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp only [Pi.div_apply]
    field_simp
  refine ((IsEquivalent.refl (u := fun _ : ℕ ↦ w * N)).mul h).congr_right
    (Eventually.of_forall fun j ↦ ?_)
  simp only [Pi.mul_apply]
  field_simp

/-- For `j ≥ 1`, `∑_{k ≥ 0} p^k / ((j+k) (j+k+1)) → 1 / j` as `p → 1` from below (proof of
eq. (25), by dominated convergence with the bound `1 / ((j+k) (j+k+1))`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Appendix F. -/
theorem tendsto_transitionSeries_nhdsLT_one {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun p : ℝ ↦ transitionSeries p j) (𝓝[<] 1) (𝓝 (1 / (j : ℝ))) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [← (hasSum_one_div_mul_add_one hj).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (hasSum_one_div_mul_add_one hj).summable
    (fun k ↦ ?_) ?_
  · have h : Continuous fun p : ℝ ↦ p ^ k / (((j : ℝ) + k) * ((j : ℝ) + k + 1)) := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp k
    have hd : (0 : ℝ) < ((j : ℝ) + k) * ((j : ℝ) + k + 1) := by positivity
    rw [Real.norm_of_nonneg (by have := hp.1.le; positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hp.1.le hp.2.le) hd.le

/-- **The low-frequency power law** (eq. (25)). For `j ≥ 1` and real `w, N`,
`w N ∑_{k ≥ 0} p^k / ((j+k) (j+k+1)) ∼ w N / j` as `p → 1` from below: as the death-to-birth ratio
`p₀` tends to `1`, the fixed-time spectrum approaches the `1/j` spectrum of a constant-size
population.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.2, eq. (25), and
Appendix F. -/
theorem isEquivalent_transitionSeries_nhdsLT_one (w N : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (fun p : ℝ ↦ w * N * transitionSeries p j) ~[𝓝[<] 1] fun _ ↦ w * N / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h := (isEquivalent_const_iff_tendsto (one_div_pos.2 hj').ne').2
    (tendsto_transitionSeries_nhdsLT_one hj)
  refine ((IsEquivalent.refl (u := fun _ : ℝ ↦ w * N)).mul h).congr_right
    (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply, Function.const_apply]
  field_simp

/-- **The transition between power laws for a tumour** (eqs. (21), (24)). For the parameters `P`
(`0 ≤ d₀ < r₀`), real `w` and natural `N`,
`w N ∑_{k ≥ 0} p₀^k / ((j+k) (j+k+1)) ∼ (w / q₀) N (1 / (j (j+1)))` as `j → ∞`: the large-`N`
fixed-time spectrum of the whole tumour follows the skeleton's `1/j²` law at high frequencies.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.2, eq. (24). -/
theorem BirthDeathParams.isEquivalent_spectrum_atTop (P : BirthDeathParams) (w : ℝ) (N : ℕ) :
    (fun j : ℕ ↦ w * N * transitionSeries P.extinctionProb j) ~[atTop]
      fun j : ℕ ↦ w / P.survivalProb * N * (1 / ((j : ℝ) * (j + 1))) :=
  isEquivalent_transitionSeries_atTop w N P.extinctionProb_mem_Ico.1 P.extinctionProb_mem_Ico.2

end Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
