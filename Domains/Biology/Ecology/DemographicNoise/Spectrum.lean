/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DemographicNoise.Model
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Flux identities and the bottom of the killed spectrum -/

open MeasureTheory Set
open scoped ENat Topology

@[expose] public section

namespace Domains.Biology.Ecology.DemographicNoise

variable (M : Coefficients)

/-- The adjoint generator on interior densities, in divergence form.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Lemma 3.4 and §3.4](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def forwardGenerator (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (fun y => variance M ε y * u y)) x / 2 - deriv (fun y => M.drift y * u y) x

/-- The derivative of variance times the Gibbs density is twice drift times the Gibbs
density, so the Gibbs density has zero probability flux in the interior when the variance
is positive there and the drift-to-variance ratio is continuous.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, (2.6), (3.2), and §3.4](https://arxiv.org/abs/2207.08883v2).

The zero-flux identity is derived here by differentiating the integrating factor. -/
theorem hasDerivAt_variance_mul_gibbs (ε x : ℝ) (hx : 0 < x)
    (hpos : ∀ y > 0, 0 < variance M ε y)
    (hcont : ContinuousOn (fun y => M.drift y / variance M ε y) (Ioi 0)) :
    HasDerivAt (fun y => variance M ε y * gibbsDensity M ε y)
      (2 * M.drift x * gibbsDensity M ε x) x := by
  let q : ℝ → ℝ := fun y => 2 * M.drift y / variance M ε y
  let e : ℝ → ℝ := fun y => Real.exp (∫ z in 1..y, q z)
  have hq : ContinuousOn q (Ioi 0) := by
    have h2 : ContinuousOn (fun y => 2 * (M.drift y / variance M ε y)) (Ioi 0) :=
      continuousOn_const.mul hcont
    have hq' : q = fun y => 2 * (M.drift y / variance M ε y) := by
      funext y
      exact mul_div_assoc _ _ _
    rwa [hq']
  have hseg : IntervalIntegrable q volume 1 x := by
    rcases le_total (1 : ℝ) x with h | h
    · refine (hq.mono (t := Icc 1 x) ?_).intervalIntegrable_of_Icc h
      exact fun _ hy => zero_lt_one.trans_le hy.1
    · refine ((hq.mono (t := Icc x 1) ?_).intervalIntegrable_of_Icc h).symm
      exact fun _ hy => hx.trans_le hy.1
  have hxN : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
  have hm : StronglyMeasurableAtFilter q (𝓝 x) :=
    ⟨Ioi 0, hxN, hq.aestronglyMeasurable measurableSet_Ioi⟩
  have hd : HasDerivAt e (q x * e x) x :=
    (intervalIntegral.integral_hasDerivAt_right hseg hm (hq.continuousAt hxN)).exp.congr_deriv
      (mul_comm _ _)
  have heq : (fun y => variance M ε y * gibbsDensity M ε y) =ᶠ[𝓝 x] e := by
    filter_upwards [hxN] with y hy
    rw [gibbsDensity_eq]
    change variance M ε y * (e y / variance M ε y) = e y
    field_simp [(hpos y hy).ne']
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [gibbsDensity_eq]
  change (2 * M.drift x / variance M ε x) * e x = 2 * M.drift x * (e x / variance M ε x)
  ring

/-- The unnormalized Gibbs profile solves the interior stationary forward equation.
This is an identity of differential expressions, not a claim of integrability or stationarity
of the absorbed process for `ε > 0`.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6) and §3.4](https://arxiv.org/abs/2207.08883v2).

The formula is derived from zero flux, without making a boundary assertion. -/
theorem forwardGenerator_gibbs_zero (ε x : ℝ) (hx : 0 < x)
    (hpos : ∀ y > 0, 0 < variance M ε y)
    (hcont : ContinuousOn (fun y => M.drift y / variance M ε y) (Ioi 0)) :
    forwardGenerator M ε (gibbsDensity M ε) x = 0 := by
  have heq : deriv (fun y => variance M ε y * gibbsDensity M ε y) =ᶠ[𝓝 x]
      fun y => 2 * (M.drift y * gibbsDensity M ε y) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y hy
    rw [(hasDerivAt_variance_mul_gibbs M ε y hy hpos hcont).deriv, mul_assoc]
  rw [forwardGenerator, heq.deriv_eq, deriv_const_mul_field]
  ring

/-- The environmental generator applied to log density is the per-capita drift minus the
Itô correction from the environmental variance. The source takes its small-density limit
at the threshold (2.5).

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equations (2.3)–(2.5)](https://arxiv.org/abs/2207.08883v2).

The log-generator identity is derived here by differentiating twice. -/
theorem generator_log_environmental (x : ℝ) : generator M 0 Real.log x =
    M.drift x / x - M.environmental x ^ 2 / (2 * x ^ 2) := by
  rw [generator, Real.deriv_log', deriv_inv]
  simp only [variance, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_neg]
  ring

/-- For a smooth test function supported compactly inside the positive half-line, the Dirichlet
energy divided by the squared Gibbs-weighted `L²` norm is its Rayleigh quotient. The form
uses the unnormalized Gibbs density because a constant renormalization cancels in the quotient.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §3.1 and proof of Lemma 3.2](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def rayleigh (ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in Ioi 0, variance M ε x * (deriv f x) ^ 2 * gibbsDensity M ε x / 2) /
    ∫ x in Ioi 0, (f x) ^ 2 * gibbsDensity M ε x

/-- The bottom of the killed Dirichlet form is the infimum over nonzero smooth test functions
with compact support in the open half-line. For positive demographic intensity, the source uses
this form core to define the self-adjoint generator. The representation by the extinction rate
is a separate statement.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §3.1 and proof of Lemma 3.2](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def principalRate (ε : ℝ) : ℝ :=
  sInf {r | ∃ f : ℝ → ℝ, f ≠ 0 ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ Ioi 0 ∧ r = rayleigh M ε f}

end Domains.Biology.Ecology.DemographicNoise
