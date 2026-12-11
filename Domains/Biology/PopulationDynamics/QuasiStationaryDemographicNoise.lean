/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Ring

/-!
# Logarithmic drift and concentration at extinction

The two independent driving noises contribute additively to the local variance. For the
zero-demographic-noise limit, applying the generator to the log of population size gives a
finite drift at low density, even though the log itself is singular at zero. The weak limit
at extinction lives on the closed half-line, not on the interior supporting the QSDs.

## References

* A. Hening, W. Qi, Z. Shen and Y. Yi, *Population dynamics under demographic and environmental
  stochasticity*, Ann. Appl. Probab. 34 (2024), 5615–5663, doi:10.1214/24-AAP2101.
  Equation and theorem numbers below are from arXiv:2207.08883v2.
-/

@[expose] public section

namespace PopulationDiffusion

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

/-- For environmental amplitude `σ(x)`, demographic variance `a(x) ≥ 0`, and real intensity
`ε`, the independent noises have total local variance `ε² a(x) + σ(x)²`. The formula is
defined algebraically for all real coefficient values.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.1) and (2.3). -/
noncomputable def localVariance (σ a : ℝ → ℝ) (ε x : ℝ) : ℝ := ε ^ 2 * a x + σ x ^ 2

/-- For real drift `b`, environmental coefficient `σ`, demographic variance `a`, and intensity
`ε`, the differential expression at `x` is `(ε² a(x) + σ(x)²) f''(x)/2 + b(x) f'(x)`.
On the positive half-line this is the generator on twice differentiable test functions for
independent Brownian noises of amplitudes `σ` and `ε √a`, with `a ≥ 0`.
Sources: Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.1) and (2.3). -/
noncomputable def generator (b σ a : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  localVariance σ a ε x * deriv (deriv f) x / 2 + b x * deriv f x

/-- For `x > 0`, the log-density drift is `b(x)/x − ((σ(x)/x)² + ε² a(x)/x²)/2`.
The coefficients and intensity are real; no derivatives of the coefficients enter this formula.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3), using `f = log`. -/
theorem generator_log (b σ a : ℝ → ℝ) (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    generator b σ a ε Real.log x = b x / x - ((σ x / x) ^ 2 + ε ^ 2 * a x / x ^ 2) / 2 := by
  have h₂ : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
    rw [Real.deriv_log']
    exact (hasDerivAt_inv hx.ne').deriv
  rw [generator, localVariance, h₂, Real.deriv_log]
  field_simp [hx.ne']
  ring

private theorem tendsto_ratio_right {f : ℝ → ℝ} {d : ℝ} (h₀ : f 0 = 0)
    (hd : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 d) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).1
    (hd.mono Ioi_subset_Ici_self)
  simpa only [slope_fun_def_field, h₀, sub_zero] using h

/-- If `b(0) = σ(0) = 0` and `b, σ` have right derivatives `β, s` at zero, then the log
population drift at demographic intensity zero tends to `β − |s|²/2` from positive densities.
This limit uses neither the sign of the growth rate nor differentiability on the negative axis.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3)–(2.5). -/
theorem tendsto_environmental_logDrift {b σ : ℝ → ℝ} (a : ℝ → ℝ) {β s : ℝ}
    (hb₀ : b 0 = 0) (hσ₀ : σ 0 = 0)
    (hb : HasDerivWithinAt b β (Ici 0) 0) (hσ : HasDerivWithinAt σ s (Ici 0) 0) :
    Tendsto (generator b σ a 0 Real.log) (𝓝[>] 0) (𝓝 (β - |s| ^ 2 / 2)) := by
  have h := (tendsto_ratio_right hb₀ hb).sub
    (((tendsto_ratio_right hσ₀ hσ).pow 2).div_const 2)
  rw [sq_abs]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [generator_log b σ a 0 (show 0 < x from hx)]

/-- If the drift and environmental noise both vanish at `x`, then at zero demographic
intensity the generator annihilates every test function there, for arbitrary `a`.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.3)–(2.4). -/
theorem generator_zero_of_common_zero {b σ : ℝ → ℝ} (a f : ℝ → ℝ) {x : ℝ}
    (hb : b x = 0) (hσ : σ x = 0) : generator b σ a 0 f x = 0 := by
  simp [generator, localVariance, hb, hσ]

/-- For a family of population probability laws on `[0,∞)`, weak convergence to the Dirac
mass at zero is equivalent to vanishing integrals for every bounded continuous real-valued
function that vanishes at zero, as the positive parameter tends to zero.
Sources: The test-function criterion in Hening, Qi, Shen and Yi, arXiv:2207.08883v2,
Theorem A(1); the equivalence with weak convergence is derived here by centering each test. -/
theorem tendsto_extinction_iff (μ : ℝ → ProbabilityMeasure ℝ≥0) :
    Tendsto μ (𝓝[>] 0) (𝓝 (diracProba 0)) ↔
      ∀ f : ℝ≥0 →ᵇ ℝ, f 0 = 0 →
        Tendsto (fun ε => ∫ x, f x ∂(μ ε : Measure ℝ≥0)) (𝓝[>] 0) (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f hf
    simpa [diracProba, hf] using h f
  · intro h f
    have hc := h (f + BoundedContinuousFunction.const _ (-(f 0))) (by simp)
    simp only [BoundedContinuousFunction.integral_add_const, probReal_univ, one_smul] at hc
    simpa [diracProba] using hc.add_const (f 0)

/-- Assume the QSD survival probabilities `S ε t` equal `exp (−rate(ε) t)` for every finite
nonnegative `t` at all sufficiently small positive intensities, and `rate(ε) → 0` as `ε ↓ 0`.
Then survival tends to one at each fixed finite nonnegative time, not necessarily uniformly
in time.
Sources: Derived from Hening, Qi, Shen and Yi, arXiv:2207.08883v2, (2.2) and Theorem B. -/
theorem tendsto_qsdSurvival {S : ℝ → ℝ≥0 → ℝ} {rate : ℝ → ℝ}
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, S ε t = Real.exp (-rate ε * t))
    (hrate : Tendsto rate (𝓝[>] 0) (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun ε => S ε t) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (hrate.neg.mul_const (t : ℝ))
  have hlim : Tendsto (fun ε => Real.exp (-rate ε * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using h
  apply hlim.congr'
  filter_upwards [hS] with ε hε using (hε t).symm

end PopulationDiffusion
