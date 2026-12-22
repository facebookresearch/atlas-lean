/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.SpeedMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-! # Demographic and environmental diffusion on the population half-line -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

@[expose] public section

namespace Domains.Biology.Ecology.DemographicNoise

/-- Drift, environmental noise amplitude, and unscaled demographic variance for the
one-population diffusion on the nonnegative density half-line.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.1)](https://arxiv.org/abs/2207.08883v2). -/
structure Coefficients where
  /-- Deterministic density drift. -/
  drift : ℝ → ℝ
  /-- Environmental Brownian amplitude (its sign need not be positive). -/
  environmental : ℝ → ℝ
  /-- Demographic variance before multiplication by the squared intensity. -/
  demographic : ℝ → ℝ

variable (M : Coefficients)

/-- Combined variance. The two Brownian drivers are independent, so the quadratic variation
has no cross term. At intensity zero only the environmental variance remains.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equations (2.1), (2.3), and §3.1](https://arxiv.org/abs/2207.08883v2). -/
def variance (ε x : ℝ) : ℝ := ε ^ 2 * M.demographic x + M.environmental x ^ 2

/-- Low-density stochastic growth rate of the environmental diffusion. The derivatives at
zero are taken from the nonnegative half-line.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.5)](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def invasionRate : ℝ :=
  derivWithin M.drift (Ici 0) 0 - |derivWithin M.environmental (Ici 0) 0| ^ 2 / 2

/-- The printed coefficient hypothesis (H). Extended real limsups allow, for instance,
`b → −∞`. The ratios in (H)(4) are ordinary real ratios on a tail on which they are defined;
this does not impose nonvanishing of `σ` on the whole interior.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, §2, hypothesis (H)](https://arxiv.org/abs/2207.08883v2). -/
structure Hypotheses : Prop where
  /-- Regularity of the drift on the closed population half-line. -/
  drift_regular : ContDiffOn ℝ 1 M.drift (Ici 0)
  /-- Drift vanishes at extinction. -/
  drift_zero : M.drift 0 = 0
  /-- Low-density deterministic growth is positive. -/
  drift_slope : 0 < derivWithin M.drift (Ici 0) 0
  /-- Drift is eventually bounded above by a negative constant. -/
  drift_tail : Filter.limsup (fun x => (M.drift x : EReal)) atTop < 0
  /-- Environmental amplitude is twice continuously differentiable. -/
  environmental_regular : ContDiffOn ℝ 2 M.environmental (Ici 0)
  /-- Environmental amplitude vanishes at zero. -/
  environmental_zero : M.environmental 0 = 0
  /-- The vanishing environmental amplitude has nonzero slope. -/
  environmental_slope : derivWithin M.environmental (Ici 0) 0 ≠ 0
  /-- Demographic variance is twice continuously differentiable. -/
  demographic_regular : ContDiffOn ℝ 2 M.demographic (Ici 0)
  /-- Demographic variance vanishes at zero. -/
  demographic_zero : M.demographic 0 = 0
  /-- Demographic variance vanishes linearly. -/
  demographic_slope : 0 < derivWithin M.demographic (Ici 0) 0
  /-- Positive demographic variance throughout the interior. -/
  demographic_pos : ∀ x > 0, 0 < M.demographic x
  /-- Environmental denominators in the limits are defined at all sufficiently large points. -/
  tail_defined : ∀ᶠ x in atTop, M.environmental x ≠ 0
  /-- Demographic variance does not dominate environmental variance at infinity. -/
  noise_ratio_tail : Filter.limsup (fun x =>
    ((M.demographic x / M.environmental x ^ 2 : ℝ) : EReal)) atTop < ⊤
  /-- The drift dominates the amplitude at infinity. -/
  amplitude_tail : Tendsto (fun x => M.drift x / |M.environmental x|) atTop atBot
  /-- The drift-to-variance ratio satisfies the dissipativity limit. -/
  variance_tail : Tendsto (fun x => x * M.drift x / M.environmental x ^ 2) atTop atBot
  /-- First derivative upper-limit condition in (H)(4). -/
  first_derivatives_tail : Filter.limsup (fun x =>
    ((M.environmental x ^ 2 / |M.drift x| * max (deriv M.demographic x / M.demographic x)
      (|deriv M.environmental x| / |M.environmental x|) : ℝ) : EReal)) atTop = 0
  /-- Second derivative upper-limit condition in (H)(4). -/
  second_derivatives_tail : Filter.limsup (fun x =>
    ((M.environmental x ^ 2 / M.drift x ^ 2 *
      max (deriv (deriv M.demographic) x)
        (max (deriv (deriv (fun y => M.environmental y ^ 2)) x) (|deriv M.drift x|)) : ℝ) :
      EReal)) atTop = 0

/-- The interior nondegeneracy used in the source's environmental Gibbs and threshold
arguments. It is explicit here: printed (H) ensures eventual nonvanishing, not this
condition at every positive density.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6), (3.1), and Lemma 3.6](https://arxiv.org/abs/2207.08883v2). -/
def InteriorNondegenerate : Prop := ∀ x > 0, M.environmental x ≠ 0

/-- On positive densities, any nonzero demographic intensity gives positive combined variance
when the demographic variance is positive, even if the environmental amplitude vanishes.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, hypothesis (H)(3) and §3.1](https://arxiv.org/abs/2207.08883v2).

This pointwise positivity is derived here from the variance sum. -/
theorem variance_pos {ε x : ℝ} (hε : ε ≠ 0) (ha : 0 < M.demographic x) :
    0 < variance M ε x :=
  add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hε) ha) (sq_nonneg _)

/-- The interior generator of the population diffusion. At `ε = 0` it is the generator
with environmental noise alone.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equations (2.3)–(2.4)](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def generator (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  variance M ε x * deriv (deriv f) x / 2 + M.drift x * deriv f x

/-- An interior point at which both the environmental amplitude and the drift vanish is
not forced away by any term of the environmental equation.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.4)](https://arxiv.org/abs/2207.08883v2).

The generator identity for the constant environmental path is derived here. -/
theorem generator_zero_of_vanishing {x : ℝ} (hb : M.drift x = 0)
    (hσ : M.environmental x = 0) (f : ℝ → ℝ) : generator M 0 f x = 0 := by
  simp [generator, variance, hb, hσ]

/-- The unnormalized Gibbs density at intensity `ε`, based at density one. This is half of
the existing scale–speed density with the combined variance as coefficient. Normalization
is only asserted below when the density is integrable and its mass is positive.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6) and §3.1](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def gibbsDensity (ε x : ℝ) : ℝ :=
  MathlibExt.Probability.Diffusion.speedDensityFrom M.drift (variance M ε) 1 x / 2

/-- The explicit Gibbs density formula with the source's normalization at the interior
basepoint `1`.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6) and §3.1](https://arxiv.org/abs/2207.08883v2). -/
theorem gibbsDensity_eq (ε x : ℝ) : gibbsDensity M ε x =
    Real.exp (∫ y in 1..x, 2 * M.drift y / variance M ε y) / variance M ε x := by
  unfold gibbsDensity MathlibExt.Probability.Diffusion.speedDensityFrom
    MathlibExt.Probability.Diffusion.scaleDensityFrom
  rw [Real.exp_neg]
  by_cases h : variance M ε x = 0
  · simp [h]
  · field_simp [h, (Real.exp_pos _).ne']

/-- Normalize the environmental Gibbs density by its total mass on the open half-line.
This totalized expression is a density of a probability law under the integrability and
positivity conditions of `gibbsLaw_isProbability`.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6) and Proposition 3.1](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def normalizedGibbs (x : ℝ) : ℝ :=
  gibbsDensity M 0 x / ∫ y in Ioi 0, gibbsDensity M 0 y

/-- The environmental Gibbs law considered as a measure on the real line, of zero mass
outside the positive densities.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, equation (2.6) and Proposition 3.1](https://arxiv.org/abs/2207.08883v2). -/
noncomputable def gibbsLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (normalizedGibbs M x))

/-- If the unnormalized environmental Gibbs density is integrable and the environmental
variance is positive on the interior, the normalized measure is a probability measure.
This does not by itself assert stationarity of the diffusion.

Source: Hening, Qi, Shen and Yi, [arXiv:2207.08883v2, Lemma 3.6 and Proposition 3.1](https://arxiv.org/abs/2207.08883v2).

The probability normalization is derived here separately from stationarity. -/
theorem gibbsLaw_isProbability (hσ : InteriorNondegenerate M)
    (hi : IntegrableOn (gibbsDensity M 0) (Ioi 0)) : IsProbabilityMeasure (gibbsLaw M) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let Z := ∫ y in Ioi 0, gibbsDensity M 0 y
  have hpos (x : ℝ) (hx : 0 < x) : 0 < gibbsDensity M 0 x := by
    rw [gibbsDensity_eq]
    exact div_pos (Real.exp_pos _) (by simpa [variance] using sq_pos_of_ne_zero (hσ x hx))
  have hae : 0 ≤ᵐ[μ] gibbsDensity M 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    exact (hpos x hx).le
  have hZ : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg_ae hae hi).mpr ?_
    have hs : Ioi (0 : ℝ) ⊆ Function.support (gibbsDensity M 0) := fun x hx => (hpos x hx).ne'
    have hm : 0 < μ (Ioi 0) := by simp [μ, Measure.restrict_apply, measurableSet_Ioi]
    exact hm.trans_le (measure_mono hs)
  have hnorm : Integrable (normalizedGibbs M) μ := hi.div_const Z
  have hn : 0 ≤ᵐ[μ] normalizedGibbs M := hae.mono fun _ hx => div_nonneg hx hZ.le
  refine ⟨?_⟩
  rw [gibbsLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hnorm hn]
  change ENNReal.ofReal (∫ x, gibbsDensity M 0 x / Z ∂μ) = 1
  rw [integral_div, div_self hZ.ne', ENNReal.ofReal_one]

end Domains.Biology.Ecology.DemographicNoise
