/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.StatisticalGenetics.EMBayesianLassoWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.MarkerEffectLODWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- Profile the natural-log likelihood over all parameters except marker `k`'s effect. -/
noncomputable def markerProfile {q : ℕ} {Nuisance : Type*} (k : Fin q)
    (ℓ : (Fin q → ℝ) → Nuisance → ℝ) (t : ℝ) : ℝ :=
  ⨆ θ : {θ : (Fin q → ℝ) × Nuisance // θ.1 k = t}, ℓ θ.val.1 θ.val.2

/-- The base-ten log likelihood ratio, given maximized natural-log likelihoods. -/
noncomputable def lodScore (L₁ L₀ : ℝ) : ℝ :=
  Real.logb 10 (Real.exp L₁ / Real.exp L₀)

/-- Natural-log likelihoods give the LOD score by division by `log 10`. -/
theorem lodScore_eq (L₁ L₀ : ℝ) :
    lodScore L₁ L₀ = (L₁ - L₀) / Real.log 10 := by
  simp [lodScore, Real.logb, Real.log_div, Real.exp_ne_zero]

/-- **LOD score and null calibration for a marker in a multi-locus model.**
The density family is the likelihood of the retained `q`-marker model; `Nuisance` contains
its other fitted parameters. The full fit has nonzero estimated marker effects, and the
restricted fit maximizes the same likelihood subject only to `γ k = 0`. Both maxima exist.
The prerequisite EM module supplies the estimation context; its wanted result is not assumed.

The null sampling law is explicit. The usual regularity conditions are supplied in profile
form: the effect can vary on a two-sided neighborhood of zero; the profile is twice
differentiable there; its normalized second derivative at zero converges to negative efficient
information `-I`, with `I > 0`; its curvature has a local Lipschitz envelope bounded in
probability; its standardized score converges to a standard normal; and the full-fit marker
effect is measurable and consistent for zero. All remaining marker effects and nuisance
parameters are profiled in both fits. These are sufficient regular likelihood conditions
for the one-restriction Wilks limit, rather than an assumption of that limit. Calibration
requires these conditions for the retained model, including when markers were selected by EM.

The exact conversion is `2 log 10`, and the exact cutoff at LOD three is `6 log 10`.
`4.6052` and `13.8155` are rounded values: `3 * 4.6052 = 13.8156`. Explicit error bounds
record their precision and the nominal tail probability rounded to `2.0 * 10⁻⁴`.
The chi-square law with one degree of freedom is represented by the square of a standard
normal, so all distributional and tail expressions use existing Mathlib Gaussian APIs.

Sources: C. L. Tamba, Y. L. Ni and Y. M. Zhang, "Iterative sure independence screening
EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies", PLoS
Computational Biology (2017), Methods, "Significance testing", equation (11),
https://doi.org/10.1371/journal.pcbi.1005357; A. W. van der Vaart, *Asymptotic Statistics*
(1998), chapter 16, for regular profile likelihood calibration. -/
public theorem_wanted marker_effect_lod
    {Ω Data Nuisance : Type*} [MeasurableSpace Ω] [MeasurableSpace Data]
    [Nonempty Nuisance] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ) (k : Fin q) (ν : ℕ → Measure Data)
    (density : ℕ → (Fin q → ℝ) → Nuisance → Data → ℝ)
    (Y : ℕ → Ω → Data) (γ₀ : Fin q → ℝ) (η₀ : Nuisance)
    (hpositive : ∀ n γ η y, 0 < density n γ η y)
    (hdensity : ∀ n γ η, Measurable (density n γ η))
    (hnormalized : ∀ n γ η, ∫⁻ y, ENNReal.ofReal (density n γ η y) ∂ν n = 1)
    (hzero : γ₀ k = 0)
    (hnullLaw : ∀ n, HasLaw (Y n)
      ((ν n).withDensity (fun y => ENNReal.ofReal (density n γ₀ η₀ y))) P)
    (ℓ : ℕ → Ω → (Fin q → ℝ) → Nuisance → ℝ)
    (hlogLikelihood : ∀ n ω γ η, ℓ n ω γ η = Real.log (density n γ η (Y n ω)))
    (γhat γnull : ℕ → Ω → Fin q → ℝ) (ηhat ηnull : ℕ → Ω → Nuisance)
    (hretained : ∀ n, ∀ᵐ ω ∂P, ∀ j, γhat n ω j ≠ 0)
    (hfullMax : ∀ n, ∀ᵐ ω ∂P, IsMaxOn
      (fun θ : (Fin q → ℝ) × Nuisance => ℓ n ω θ.1 θ.2)
      Set.univ (γhat n ω, ηhat n ω))
    (hnullMax : ∀ n, ∀ᵐ ω ∂P, γnull n ω k = 0 ∧ IsMaxOn
      (fun θ : (Fin q → ℝ) × Nuisance => ℓ n ω θ.1 θ.2)
      {θ | θ.1 k = 0} (γnull n ω, ηnull n ω))
    (hfitMeas : ∀ n, AEMeasurable (fun ω => γhat n ω k) P)
    (hfullMeas : ∀ n, AEMeasurable (fun ω => ℓ n ω (γhat n ω) (ηhat n ω)) P)
    (hnullMeas : ∀ n, AEMeasurable (fun ω => ℓ n ω (γnull n ω) (ηnull n ω)) P)
    (profile : ℕ → Ω → ℝ → ℝ)
    (hprofile : ∀ n ω t, profile n ω t = markerProfile k (ℓ n ω) t)
    (δ I m : ℝ) (hδ : 0 < δ) (hI : 0 < I) (M : ℕ → Ω → ℝ)
    (hdiff : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      DifferentiableAt ℝ (profile n ω) t)
    (hscoreDiff : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      DifferentiableAt ℝ (deriv (profile n ω)) t)
    (hcurvature : ∀ n, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      |deriv (deriv (profile n ω)) t - deriv (deriv (profile n ω)) 0| ≤
        (n : ℝ) * M n ω * |t|)
    (hMnonneg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ M n ω)
    (hMMeas : ∀ n, AEMeasurable (M n) P)
    (hMlimit : TendstoInMeasure P M atTop (fun _ => m))
    (hinfoMeas : ∀ n, AEMeasurable (fun ω => deriv (deriv (profile n ω)) 0) P)
    (hinfo : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * deriv (deriv (profile n ω)) 0)
      atTop (fun _ => -I))
    (hscore : TendstoInDistribution
      (fun n ω => deriv (profile n ω) 0 / Real.sqrt ((n : ℝ) * I))
      atTop (fun z : ℝ => z) (fun _ => P) (gaussianReal 0 1))
    (hconsistent : TendstoInMeasure P (fun n ω => γhat n ω k) atTop (fun _ => 0)) :
    let L₁ : ℕ → Ω → ℝ := fun n ω => ℓ n ω (γhat n ω) (ηhat n ω)
    let L₀ : ℕ → Ω → ℝ := fun n ω => ℓ n ω (γnull n ω) (ηnull n ω)
    let D : ℕ → Ω → ℝ := fun n ω => lodScore (L₁ n ω) (L₀ n ω)
    let pnom : ℝ := ((gaussianReal 0 1) {z : ℝ | 6 * Real.log 10 < z ^ 2}).toReal
    (∀ n, ∀ᵐ ω ∂P,
      L₁ n ω = profile n ω (γhat n ω k) ∧ L₀ n ω = profile n ω 0 ∧
      D n ω = (L₁ n ω - L₀ n ω) / Real.log 10 ∧
      D n ω = -2 * (L₀ n ω - L₁ n ω) / (2 * Real.log 10) ∧
      |-2 * (L₀ n ω - L₁ n ω) / 4.6052 - D n ω| ≤
        (0.00005 / 4.6052) * |D n ω| ∧
      2 * Real.log 10 * D n ω = 2 * (L₁ n ω - L₀ n ω) ∧
      |4.6052 * D n ω - 2 * Real.log 10 * D n ω| ≤ 0.00005 * |D n ω| ∧
      (3 ≤ D n ω ↔ 6 * Real.log 10 ≤ 2 * (L₁ n ω - L₀ n ω))) ∧
    TendstoInDistribution (fun n ω => 2 * Real.log 10 * D n ω)
      atTop (fun z : ℝ => z ^ 2) (fun _ => P) (gaussianReal 0 1) ∧
    Tendsto (fun n => P {ω | 3 ≤ D n ω}) atTop
      (𝓝 ((gaussianReal 0 1) {z : ℝ | 6 * Real.log 10 < z ^ 2})) ∧
    |2 * Real.log 10 - 4.6052| < 0.00005 ∧
    |6 * Real.log 10 - 13.8155| < 0.00005 ∧
    (3 : ℝ) * 4.6052 = 13.8156 ∧
    |(3 : ℝ) * 4.6052 - 6 * Real.log 10| < 0.0001 ∧
    pnom = ((gaussianReal 0 1) {z : ℝ | 3 * (2 * Real.log 10) < z ^ 2}).toReal ∧
    (∀ c ∈ ({6 * Real.log 10, 13.8155, 3 * 4.6052} : Set ℝ),
      |((gaussianReal 0 1) {z : ℝ | c < z ^ 2}).toReal - 0.0002| < 0.000005)

end WantedExt.Biology.StatisticalGenetics.MarkerEffectLODWanted
