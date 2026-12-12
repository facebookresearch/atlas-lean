/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Analytic mean and variance

For a complex function `f` holomorphic at `1` with `f 1 ≠ 0`, Flajolet and Sedgewick define its
analytic mean `m(f) = f'(1) / f(1)` and analytic variance
`v(f) = (f''(1) + f'(1)) / f(1) - (f'(1) / f(1))²` (`analyticMean`, `analyticVariance`).

* `deriv_log_comp_exp_div`: they are the first and second derivatives at `0` of
  `s ↦ log (f (e^s) / f 1)`, the principal logarithm, which is the local logarithm vanishing at
  `0`.
* `analyticMean_analyticVariance_pgf`: if `X` is a random variable with values in the
  nonnegative integers whose generating series `∑ₖ P(X = k) rᵏ` converges for some `r > 1`, then
  the analytic mean and variance of its probability generating function `f(z) = ∑ₖ P(X = k) zᵏ`
  are the expectation and the variance of `X`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §IX.5, Eq. (27) and the paragraph after it, p. 645, and Note IX.21, p. 647.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Filter Topology

/-- **Analytic mean.** For a function `f : ℂ → ℂ`, its analytic mean is
`m(f) = f'(1) / f(1)`, where `f'(1)` is the complex derivative `deriv f 1`. The definition is
meant for `f` holomorphic at `1` with `f(1) ≠ 0`; otherwise `deriv f 1 = 0` or the division by
`f(1) = 0` makes it `0` (Lean's conventions).

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
§IX.5, Eq. (27), p. 645. -/
noncomputable def analyticMean (f : ℂ → ℂ) : ℂ :=
  deriv f 1 / f 1

/-- **Analytic variance.** For a function `f : ℂ → ℂ`, its analytic variance is
`v(f) = (f''(1) + f'(1)) / f(1) - (f'(1) / f(1))²`, where `f'(1)` is the complex derivative
`deriv f 1` and `f''(1)` is `deriv (deriv f) 1`. The definition is meant for `f` holomorphic at
`1` with `f(1) ≠ 0`; otherwise Lean's conventions (`deriv` is `0` where a function is not
differentiable, `x / 0 = 0`) give it some value.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
§IX.5, Eq. (27), p. 645. -/
noncomputable def analyticVariance (f : ℂ → ℂ) : ℂ :=
  (deriv (deriv f) 1 + deriv f 1) / f 1 - (deriv f 1 / f 1) ^ 2

/-- **The analytic mean and variance are logarithmic derivatives.** Let `f : ℂ → ℂ` be
holomorphic at `1` with `f(1) ≠ 0`, and let `L(s) = log (f(e^s) / f(1))`, with the principal
logarithm `Complex.log`. Near `s = 0` the argument `f(e^s) / f(1)` is close to `1`, so `L` is
the local logarithm of `f(e^s) / f(1)` that vanishes at `0`. Then `L'(0) = m(f)`
(`analyticMean`) and `L''(0) = v(f)` (`analyticVariance`), the derivatives being complex
derivatives in `s`.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
§IX.5, the paragraph after Eq. (27), p. 645, and Note IX.21, p. 647. -/
theorem deriv_log_comp_exp_div {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (h1 : f 1 ≠ 0) :
    deriv (fun s => log (f (exp s) / f 1)) 0 = analyticMean f ∧
      deriv (deriv fun s => log (f (exp s) / f 1)) 0 = analyticVariance f := by
  -- Near `0`, `f` is analytic at `e^s` and `f(e^s) / f(1)` lies in the slit plane.
  have hexp : Tendsto exp (𝓝 0) (𝓝 1) := by
    simpa using Complex.continuous_exp.tendsto 0
  have han : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ f (exp s) :=
    hexp.eventually hf.eventually_analyticAt
  have hcont : ContinuousAt (fun s => f (exp s) / f 1) 0 := by
    have : ContinuousAt (fun s => f (exp s)) 0 := by
      have hf1 : ContinuousAt f (exp 0) := by simpa using hf.continuousAt
      exact hf1.comp Complex.continuous_exp.continuousAt
    exact this.div_const _
  have hslit : ∀ᶠ s in 𝓝 (0 : ℂ), f (exp s) / f 1 ∈ slitPlane := by
    apply hcont.eventually_mem
    simpa [div_self h1] using isOpen_slitPlane.mem_nhds one_mem_slitPlane
  -- The first derivative near `0`.
  let D : ℂ → ℂ := fun s => deriv f (exp s) * exp s / f (exp s)
  have hderiv : ∀ᶠ s in 𝓝 (0 : ℂ),
      HasDerivAt (fun s => log (f (exp s) / f 1)) (D s) s := by
    filter_upwards [han, hslit] with s hs hsl
    have hne : f (exp s) ≠ 0 := by
      intro h
      apply slitPlane_ne_zero hsl
      simp [h]
    have h' : HasDerivAt (fun s => f (exp s) / f 1) (deriv f (exp s) * exp s / f 1) s :=
      (hs.differentiableAt.hasDerivAt.comp s (hasDerivAt_exp s)).div_const (f 1)
    convert h'.clog hsl using 1
    simp only [D]
    field_simp
  have hEq : deriv (fun s => log (f (exp s) / f 1)) =ᶠ[𝓝 0] D :=
    hderiv.mono fun s hs => hs.deriv
  refine ⟨?_, ?_⟩
  · rw [hEq.eq_of_nhds]
    simp [D, analyticMean]
  · rw [hEq.deriv_eq]
    -- The derivative of `D` at `0`.
    have hd1 : HasDerivAt (fun s => deriv f (exp s)) (deriv (deriv f) 1 * exp 0) 0 := by
      have : HasDerivAt (deriv f) (deriv (deriv f) (exp 0)) (exp 0) := by
        simpa using hf.deriv.differentiableAt.hasDerivAt
      simpa [Function.comp_def] using this.comp 0 (hasDerivAt_exp 0)
    have hd3 : HasDerivAt (fun s => f (exp s)) (deriv f 1 * exp 0) 0 := by
      have : HasDerivAt f (deriv f (exp 0)) (exp 0) := by
        simpa using hf.differentiableAt.hasDerivAt
      simpa [Function.comp_def] using this.comp 0 (hasDerivAt_exp 0)
    have hD := (hd1.mul (hasDerivAt_exp 0)).div hd3 (by simpa using h1)
    change deriv ((fun s => deriv f (exp s)) * exp / fun s => f (exp s)) 0 = _
    rw [hD.deriv]
    simp only [Pi.mul_apply, exp_zero, mul_one, analyticVariance]
    field_simp

/-- `∑ₖ pₖ kʲ ρᵏ` converges when `∑ₖ pₖ rᵏ` converges with `0 ≤ pₖ` and `0 ≤ ρ < r`. -/
private theorem summable_mul_pow_mul_pow {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {r ρ : ℝ}
    (hr : Summable fun n => p n * r ^ n) (hρ0 : 0 ≤ ρ) (hρr : ρ < r) (j : ℕ) :
    Summable fun n => p n * ((n : ℝ) ^ j * ρ ^ n) := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ0 hρr
  have hq : |ρ / r| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ0 hr0.le), div_lt_one hr0]
    exact hρr
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one j hq
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ j * (ρ / r) ^ n ≤ 1 :=
    hlim.eventually (ge_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat hr ?_
  filter_upwards [hev] with n hn
  have hpos : 0 ≤ (n : ℝ) ^ j * ρ ^ n := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (hp n) hpos)]
  have hsplit : (n : ℝ) ^ j * ρ ^ n = r ^ n * ((n : ℝ) ^ j * (ρ / r) ^ n) := by
    rw [div_pow]
    field_simp
  rw [hsplit, ← mul_assoc]
  have hpr : 0 ≤ p n * r ^ n := mul_nonneg (hp n) (pow_nonneg hr0.le n)
  calc p n * r ^ n * ((n : ℝ) ^ j * (ρ / r) ^ n) ≤ p n * r ^ n * 1 :=
        mul_le_mul_of_nonneg_left hn hpr
    _ = p n * r ^ n := mul_one _

/-- The analytic mean and variance of `∑ₖ pₖ zᵏ` for a law `p` on `ℕ` whose generating series
converges at some `r > 1` are its mean `∑ₖ k pₖ` and variance `∑ₖ k² pₖ - (∑ₖ k pₖ)²`. -/
private theorem analyticMean_analyticVariance_of_summable {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : HasSum p 1) {r : ℝ} (hr1 : 1 < r) (hr : Summable fun n => p n * r ^ n) :
    let f : ℂ → ℂ := fun z => ∑' n, (p n : ℂ) * z ^ n
    AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧ (Summable fun n : ℕ => (n : ℝ) * p n) ∧
      (Summable fun n : ℕ => (n : ℝ) ^ 2 * p n) ∧
      analyticMean f = ((∑' n : ℕ, (n : ℝ) * p n : ℝ) : ℂ) ∧
      analyticVariance f =
        ((∑' n : ℕ, (n : ℝ) ^ 2 * p n - (∑' n : ℕ, (n : ℝ) * p n) ^ 2 : ℝ) : ℂ) := by
  intro f
  -- Work on the disc of radius `ρ = (1 + r) / 2`, between `1` and `r`.
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have hρr : ρ < r := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set U : Set ℂ := Metric.ball 0 ρ with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have h1U : (1 : ℂ) ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right, norm_one]
    exact hρ1
  have hnorm : ∀ w ∈ U, ‖w‖ ≤ ρ := fun w hw => by
    rw [hU, Metric.mem_ball, dist_zero_right] at hw
    exact hw.le
  -- The terms, their derivatives and second derivatives.
  let F : ℕ → ℂ → ℂ := fun n w => (p n : ℂ) * w ^ n
  let G : ℕ → ℂ → ℂ := fun n w => (p n : ℂ) * ((n : ℂ) * w ^ (n - 1))
  let H : ℕ → ℂ → ℂ := fun n w => (p n : ℂ) * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1)))
  have hFd : ∀ n w, HasDerivAt (F n) (G n w) w := fun n w => by
    simpa [F, G] using (hasDerivAt_pow n w).const_mul (p n : ℂ)
  have hGd : ∀ n w, HasDerivAt (G n) (H n w) w := fun n w => by
    simpa [G, H, mul_assoc] using
      ((hasDerivAt_pow (n - 1) w).const_mul (n : ℂ)).const_mul (p n : ℂ)
  -- Summable bounds on `U`.
  have hs0 : Summable fun n => p n * ρ ^ n := by
    simpa using summable_mul_pow_mul_pow hp hr hρ0 hρr 0
  have hs1 : Summable fun n => p n * ((n : ℝ) ^ 1 * ρ ^ n) :=
    summable_mul_pow_mul_pow hp hr hρ0 hρr 1
  have hs2 : Summable fun n => p n * ((n : ℝ) ^ 2 * ρ ^ n) :=
    summable_mul_pow_mul_pow hp hr hρ0 hρr 2
  have hpowle : ∀ n w, w ∈ U → ∀ m ≤ n, ‖w‖ ^ m ≤ ρ ^ n := fun n w hw m hm =>
    (pow_le_pow_left₀ (norm_nonneg w) (hnorm w hw) m).trans (pow_le_pow_right₀ hρ1.le hm)
  have hFle : ∀ n w, w ∈ U → ‖F n w‖ ≤ p n * ρ ^ n := fun n w hw => by
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp n)]
    exact mul_le_mul_of_nonneg_left (hpowle n w hw n le_rfl) (hp n)
  have hGle : ∀ n w, w ∈ U → ‖G n w‖ ≤ p n * ((n : ℝ) ^ 1 * ρ ^ n) := fun n w hw => by
    simp only [G, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp n),
      Complex.norm_natCast, pow_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpowle n w hw (n - 1) (Nat.sub_le n 1)) (Nat.cast_nonneg n))
      (hp n)
  have hHle : ∀ n w, w ∈ U → ‖H n w‖ ≤ p n * ((n : ℝ) ^ 2 * ρ ^ n) := fun n w hw => by
    simp only [H, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp n),
      Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (hp n)
    rw [pow_two, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact mul_le_mul h1 (hpowle n w hw (n - 1 - 1) (by omega)) (by positivity)
      (Nat.cast_nonneg n)
  have hFdiff : ∀ n, DifferentiableOn ℂ (F n) U := fun n w _ =>
    (hFd n w).differentiableAt.differentiableWithinAt
  have hGdiff : ∀ n, DifferentiableOn ℂ (G n) U := fun n w _ =>
    (hGd n w).differentiableAt.differentiableWithinAt
  -- `f` is holomorphic on `U`, hence analytic at `1`.
  have hfU : DifferentiableOn ℂ f U :=
    Complex.differentiableOn_tsum_of_summable_norm hs0 hFdiff hUo hFle
  have hfan : AnalyticAt ℂ f 1 := hfU.analyticAt (hUo.mem_nhds h1U)
  -- First derivative: `f' = ∑ G n` on `U`.
  have hf' : ∀ w ∈ U, HasSum (fun n => G n w) (deriv f w) := fun w hw => by
    have := Complex.hasSum_deriv_of_summable_norm hs0 hFdiff hUo hFle hw
    simpa [(hFd _ w).deriv] using this
  have hf'eq : deriv f =ᶠ[𝓝 1] fun w => ∑' n, G n w := by
    filter_upwards [hUo.mem_nhds h1U] with w hw
    exact (hf' w hw).tsum_eq.symm
  -- Second derivative: `f'' = ∑ H n` at `1`.
  have hf'' : HasSum (fun n => H n 1) (deriv (deriv f) 1) := by
    rw [hf'eq.deriv_eq]
    have := Complex.hasSum_deriv_of_summable_norm hs1 hGdiff hUo hGle h1U
    simpa [(hGd _ 1).deriv] using this
  -- Real series.
  have hm : Summable fun n : ℕ => (n : ℝ) * p n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (hp n))
      (fun n => ?_) hs1
    rw [pow_one, mul_comm ((n : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ hρ1.le)) (hp n)
  have hm2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * p n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hp n))
      (fun n => ?_) hs2
    rw [mul_comm ((n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ1.le)) (hp n)
  -- Values at `1`.
  have hf1 : f 1 = 1 := by
    simp only [f, one_pow, mul_one]
    rw [← Complex.ofReal_tsum, hsum.tsum_eq, Complex.ofReal_one]
  have hG1 : HasSum (fun n : ℕ => ((((n : ℝ) * p n : ℝ)) : ℂ)) (deriv f 1) := by
    convert hf' 1 h1U using 1
    funext n
    simp [G, mul_comm]
  have hH1 : HasSum (fun n : ℕ => ((((n : ℝ) ^ 2 * p n - (n : ℝ) * p n : ℝ)) : ℂ))
      (deriv (deriv f) 1) := by
    convert hf'' using 1
    funext n
    simp only [H, one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn]
      push_cast
      ring
  have hd1 : deriv f 1 = ((∑' n : ℕ, (n : ℝ) * p n : ℝ) : ℂ) := by
    rw [hG1.tsum_eq.symm, Complex.ofReal_tsum]
  have hd2 : deriv (deriv f) 1 =
      ((∑' n : ℕ, (n : ℝ) ^ 2 * p n - ∑' n : ℕ, (n : ℝ) * p n : ℝ) : ℂ) := by
    rw [hH1.tsum_eq.symm, ← hm2.tsum_sub hm, Complex.ofReal_tsum]
  refine ⟨hfan, hf1, hm, hm2, ?_, ?_⟩
  · rw [analyticMean, hd1, hf1, div_one]
  · rw [analyticVariance, hd1, hd2, hf1, div_one, div_one]
    push_cast
    ring

open MeasureTheory ProbabilityTheory

/-- For a measurable `X : Ω → ℕ` under a finite measure and `g : ℕ → ℝ` with
`∑ₖ μ(X = k) |g k|` finite, `g ∘ X` is integrable and `∫ g(X) dμ = ∑ₖ μ(X = k) g(k)`. -/
private theorem integrable_and_hasSum_integral_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {g : ℕ → ℝ}
    (hg : Summable fun k => μ.real (X ⁻¹' {k}) * ‖g k‖) :
    Integrable (fun ω => g (X ω)) μ ∧
      HasSum (fun k => μ.real (X ⁻¹' {k}) * g k) (∫ ω, g (X ω) ∂μ) := by
  have hν : ∀ k, μ.map X {k} = μ (X ⁻¹' {k}) := fun k =>
    Measure.map_apply hX (measurableSet_singleton k)
  have hc : ∀ k, μ.map X {k} ≠ ⊤ := fun k => measure_ne_top _ _
  have hs : Summable fun k => (μ.map X {k}).toReal * ‖g (id k)‖ := by
    simpa [hν, measureReal_def] using hg
  have hsum : (Measure.sum fun k => μ.map X {k} • Measure.dirac (id k)) = μ.map X := by
    simp [Measure.sum_smul_dirac (μ.map X)]
  have hmeas : AEStronglyMeasurable g (μ.map X) :=
    (measurable_of_countable g).aestronglyMeasurable
  have hint : Integrable g (μ.map X) := by
    simpa [hsum] using integrable_sum_dirac (f := g) (x := id) hc hs
  refine ⟨(integrable_map_measure hmeas hX.aemeasurable).1 hint, ?_⟩
  rw [← integral_map hX.aemeasurable hmeas]
  have := hasSum_integral_sum_dirac (f := g) (x := id) hc hs
  rw [hsum] at this
  simpa [hν, measureReal_def, smul_eq_mul] using this

/-- **Analytic mean and variance of a probability generating function.** Let `X` be a random
variable with values in the nonnegative integers on a probability space `(Ω, μ)`, with law
`pₖ = P(X = k)`, and suppose that its generating series converges beyond `1`: `∑ₖ pₖ rᵏ`
converges for some `r > 1`. Let `f(z) = ∑ₖ pₖ zᵏ` be its probability generating function. Then
`f` is holomorphic at `1` with `f(1) = 1`, and its analytic mean `m(f)` (`analyticMean`) and
analytic variance `v(f)` (`analyticVariance`) are the expectation `E[X]` and the variance
`Var(X)` of `X`.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
§IX.5, the paragraph after Eq. (27), p. 645. -/
theorem analyticMean_analyticVariance_pgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {r : ℝ} (hr1 : 1 < r)
    (hr : Summable fun n => μ.real (X ⁻¹' {n}) * r ^ n) :
    let f : ℂ → ℂ := fun z => ∑' n, (μ.real (X ⁻¹' {n}) : ℂ) * z ^ n
    AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧
      analyticMean f = ((∫ ω, (X ω : ℝ) ∂μ : ℝ) : ℂ) ∧
      analyticVariance f = ((variance (fun ω => (X ω : ℝ)) μ : ℝ) : ℂ) := by
  intro f
  set p : ℕ → ℝ := fun n => μ.real (X ⁻¹' {n}) with hpdef
  have hp : ∀ n, 0 ≤ p n := fun n => measureReal_nonneg
  have hp1 : Summable p := by
    refine Summable.of_nonneg_of_le hp (fun n => ?_) hr
    exact le_mul_of_one_le_right (hp n) (one_le_pow₀ hr1.le)
  -- `∑ₖ pₖ = 1`.
  have hsum : HasSum p 1 := by
    have h := (integrable_and_hasSum_integral_comp hX (g := fun _ => (1 : ℝ))
      (by simpa using hp1)).2
    simpa [p] using h
  obtain ⟨han, h1, hm, hm2, hmean, hvar⟩ :=
    analyticMean_analyticVariance_of_summable hp hsum hr1 hr
  -- `E[X] = ∑ₖ k pₖ` and `E[X²] = ∑ₖ k² pₖ`.
  have hE1 := integrable_and_hasSum_integral_comp hX (g := fun k => (k : ℝ))
    (by simpa [p, mul_comm] using hm)
  have hE2 := integrable_and_hasSum_integral_comp hX (g := fun k => (k : ℝ) ^ 2)
    (by simpa [p, mul_comm] using hm2)
  have hmeanX : ∫ ω, (X ω : ℝ) ∂μ = ∑' n : ℕ, (n : ℝ) * p n := by
    rw [← hE1.2.tsum_eq]
    simp only [p, mul_comm]
  have hmeanX2 : ∫ ω, (X ω : ℝ) ^ 2 ∂μ = ∑' n : ℕ, (n : ℝ) ^ 2 * p n := by
    rw [← hE2.2.tsum_eq]
    simp only [p, mul_comm]
  have hmemLp : MemLp (fun ω => (X ω : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq hE1.1.aestronglyMeasurable).2 hE2.1
  have hvarX : variance (fun ω => (X ω : ℝ)) μ =
      ∑' n : ℕ, (n : ℝ) ^ 2 * p n - (∑' n : ℕ, (n : ℝ) * p n) ^ 2 := by
    rw [variance_eq_sub hmemLp]
    simp only [Pi.pow_apply]
    rw [hmeanX2, hmeanX]
  refine ⟨han, h1, ?_, ?_⟩
  · rw [hmeanX]
    exact hmean
  · rw [hvarX]
    exact hvar

end MetaMathlibExt
