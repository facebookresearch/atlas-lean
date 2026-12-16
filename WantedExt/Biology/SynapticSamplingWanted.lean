/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Martingale.Basic

@[expose] public section

namespace WantedExt.Biology.SynapticSamplingWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-- The parameter space $\mathbb{R}^M$ of vectors $\theta = (\theta_1, \dots, \theta_M)$ of $M$ real
network parameters, with its usual Borel structure and Lebesgue measure. -/
abbrev Parameters (M : ℕ) := Fin M → ℝ

/-- The posterior density $p(\theta \mid x) = p(x, \theta) / \int p(x, \eta)\, d\eta$ of the
parameters $\theta \in \mathbb{R}^M$ at a fixed input $x$: the joint density divided by its
evidence, the Lebesgue integral of $p(x, \cdot)$ over $\mathbb{R}^M$ (the value is $0$ when that
integral is $0$ or undefined). -/
noncomputable def posterior {𝒳 : Type*} {M : ℕ}
    (joint : 𝒳 → Parameters M → ℝ) (x : 𝒳) (θ : Parameters M) : ℝ :=
  joint x θ / ∫ η, joint x η

/-- The normalizing integral $\mathcal{Z} = \int q(\theta)^{1/T}\, d\theta$ (Lebesgue integral over
$\mathbb{R}^M$) of a function $q \colon \mathbb{R}^M \to \mathbb{R}$ at temperature $T$; with $q$
the posterior it normalizes the tempered posterior (the value is $0$ when the integral is
undefined). -/
noncomputable def normalizer {M : ℕ} (q : Parameters M → ℝ) (T : ℝ) : ℝ :=
  ∫ θ, (q θ) ^ (1 / T)

/-- The normalized tempered density $\theta \mapsto q(\theta)^{1/T} / \mathcal{Z}$ on
$\mathbb{R}^M$, where $\mathcal{Z} = \int q(\eta)^{1/T}\, d\eta$ is the normalizer, for a function
$q$ (the posterior, for synaptic sampling) and a temperature $T$ (the value is $0$ when
$\mathcal{Z} = 0$). -/
noncomputable def temperedDensity {M : ℕ} (q : Parameters M → ℝ) (T : ℝ)
    (θ : Parameters M) : ℝ :=
  (q θ) ^ (1 / T) / normalizer q T

/-- The measure with the normalized tempered posterior density. -/
noncomputable def temperedLaw {M : ℕ} (q : Parameters M → ℝ) (T : ℝ) :
    Measure (Parameters M) :=
  volume.withDensity (fun θ => ENNReal.ofReal (temperedDensity q T θ))

/-- The $i$-th coordinate of the drift of the synaptic-sampling dynamics, $b(\theta_i)\,
\partial_{\theta_i} \log p(\theta) + b(\theta_i)\, \partial_{\theta_i} \log p(x \mid \theta) + T\,
b'(\theta_i)$, for a prior $p(\theta)$, a likelihood $p(x \mid \theta)$ at a fixed input $x$, a
sampling-speed function $b \colon \mathbb{R} \to \mathbb{R}$ and a temperature $T$; the last term is
the Itô correction $T\, b'(\theta_i)$ (each derivative is read as $0$ where it does not exist). -/
noncomputable def samplingDrift {𝒳 : Type*} {M : ℕ} (prior : Parameters M → ℝ)
    (likelihood : 𝒳 → Parameters M → ℝ) (x : 𝒳)
    (b : ℝ → ℝ) (T : ℝ) (θ : Parameters M) (i : Fin M) : ℝ :=
  b (θ i) * lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) +
    b (θ i) * lineDeriv ℝ (fun η => Real.log (likelihood x η)) θ (Pi.single i 1) +
    T * deriv b (θ i)

/-- The generator $\mathcal{L} f(\theta) = \sum_{i=1}^{M} \big( A_i(\theta)\, \partial_{\theta_i}
f(\theta) + T\, b(\theta_i)\, \partial_{\theta_i}^2 f(\theta) \big)$ of the Itô SDE
$d\theta_i = A_i(\theta)\, dt + \sqrt{2 T b(\theta_i)}\, dW_i$ ($i = 1, \dots, M$, independent
Brownian motions $W_i$), where $A_i$ is the sampling drift: its diagonal covariance is
$2 T b(\theta_i)$, so the second-derivative coefficient is $T b(\theta_i)$ (each derivative is read
as $0$ where it does not exist). -/
noncomputable def samplingGenerator {𝒳 : Type*} {M : ℕ} (prior : Parameters M → ℝ)
    (likelihood : 𝒳 → Parameters M → ℝ) (x : 𝒳)
    (b : ℝ → ℝ) (T : ℝ) (f : Parameters M → ℝ) (θ : Parameters M) : ℝ :=
  ∑ i, (samplingDrift prior likelihood x b T θ i *
      lineDeriv ℝ f θ (Pi.single i 1) +
    T * b (θ i) *
      lineDeriv ℝ (fun η => lineDeriv ℝ f η (Pi.single i 1)) θ (Pi.single i 1))

/-- A conservative Markov realization of the sampling SDE, encoded by its continuous-path
martingale problem on compactly supported `C²` test functions. The diagonal generator
corresponds to independent standard Wiener drivers with coefficients `√(2 T b(θᵢ))`.
The family `P θ` starts at each deterministic parameter vector, and `κ` gives its transitions.
This specifies the dynamics without an integrability restriction on unbounded coordinates.

For the martingale-problem formulation of an Itô diffusion, see I. Karatzas and S. E. Shreve,
*Brownian Motion and Stochastic Calculus*, second edition, Chapter 5. -/
structure IsSamplingDynamics {𝒳 : Type*} {M : ℕ} {Ω : Type*}
    [mΩ : MeasurableSpace Ω]
    (prior : Parameters M → ℝ) (likelihood : 𝒳 → Parameters M → ℝ)
    (x : 𝒳) (b : ℝ → ℝ) (T : ℝ)
    (P : Parameters M → Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Parameters M) (κ : ℝ≥0 → Kernel (Parameters M) (Parameters M)) :
    Prop where
  /-- Every transition preserves total probability. -/
  markovKernel : ∀ t, IsMarkovKernel (κ t)
  /-- The time-zero transition is the identity. -/
  zero : κ 0 = Kernel.id
  /-- Chapman–Kolmogorov composition. -/
  comp : ∀ s t, κ (s + t) = κ t ∘ₖ κ s
  /-- Each starting point has a probability law on the realization space. -/
  probability : ∀ θ, IsProbabilityMeasure (P θ)
  /-- The process is strongly adapted to the filtration. -/
  adapted : StronglyAdapted F X
  /-- Paths are continuous and remain in the parameter space for all finite times. -/
  continuous : ∀ θ, ∀ᵐ ω ∂P θ, Continuous (fun t => X t ω)
  /-- The initial parameter vector is deterministic. -/
  initial : ∀ θ, ∀ᵐ ω ∂P θ, X 0 ω = θ
  /-- The one-time distributions agree with the transition kernels. -/
  law : ∀ θ t, (P θ).map (X t) = κ t θ
  /-- The conditional transition law depends only on the present state. -/
  markov : ∀ θ s t (f : Parameters M → ℝ), Measurable f →
    BddAbove (Set.range (fun η => |f η|)) →
    (P θ)[(fun ω => f (X (s + t) ω)) | F s] =ᵐ[P θ]
      (fun ω => ∫ η, f η ∂κ t (X s ω))
  /-- The compensated test-function process is a martingale for the sampling generator. -/
  martingale : ∀ θ (f : Parameters M → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
    Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
      ∫ u in (0 : ℝ)..(t : ℝ),
        samplingGenerator prior likelihood x b T f (X u.toNNReal ω)) F (P θ)

/-- **Langevin synaptic sampling.** For a strictly positive joint probability density
relative to a sigma-finite input reference measure and parameter Lebesgue measure,
continuous and `C²` in the parameters for each input, a positive `C²` speed `b`, and `T > 0`,
the conservative sampling dynamics has the normalized tempered posterior as its unique
stationary probability law, provided the tempered density is integrable. At `T = 1` this
integrability is automatic; with constant speed the stationary law is exactly the posterior.
Increasing temperature reduces every ordered density ratio, whenever both normalizing
integrals are finite. Counting and Lebesgue reference measures cover discrete and continuous
inputs respectively; no topology on the input space is required.

The input has finite evidence, and the positive prior and likelihood factors are normalized
and `C²` in parameters so that the displayed logarithmic drift is defined. These conditions
make explicit the conditional posterior and differentiability implicit in the source's setting.
The dynamics is a conservative continuous-path Markov diffusion, expressed by the
martingale problem `IsSamplingDynamics`; no stationary-law assertion is assumed.

Source: D. Kappel, S. Habenschuss, R. Legenstein, and W. Maass,
"Network Plasticity as Bayesian Inference", PLoS Computational Biology (2015), Methods,
"Learning a posterior distribution through stochastic synaptic plasticity",
equations (12)–(14) and Theorem 1, https://doi.org/10.1371/journal.pcbi.1004485. -/
theorem_wanted sampling_unique_stationary {𝒳 : Type*} {M : ℕ} {Ω : Type*}
    [MeasurableSpace 𝒳] [mΩ : MeasurableSpace Ω]
    (ν : Measure 𝒳) [SigmaFinite ν]
    (joint : 𝒳 → Parameters M → ℝ)
    (prior : Parameters M → ℝ) (likelihood : 𝒳 → Parameters M → ℝ)
    (hjointPos : ∀ x θ, 0 < joint x θ)
    (hjointContinuous : ∀ x, Continuous (joint x))
    (hjointSmooth : ∀ x, ContDiff ℝ 2 (joint x))
    (hjointIntegrable : Integrable (fun z : 𝒳 × Parameters M => joint z.1 z.2)
      (ν.prod volume))
    (hjointIntegral : ∫ z : 𝒳 × Parameters M, joint z.1 z.2 ∂(ν.prod volume) = 1)
    (hfactor : ∀ x θ, joint x θ = prior θ * likelihood x θ)
    (hpriorPos : ∀ θ, 0 < prior θ) (hpriorSmooth : ContDiff ℝ 2 prior)
    (hpriorIntegrable : Integrable prior) (hpriorIntegral : ∫ θ, prior θ = 1)
    (hlikelihoodPos : ∀ x θ, 0 < likelihood x θ)
    (hlikelihoodSmooth : ∀ x, ContDiff ℝ 2 (likelihood x))
    (hlikelihoodIntegrable : ∀ θ, Integrable (fun x => likelihood x θ) ν)
    (hlikelihoodIntegral : ∀ θ, ∫ x, likelihood x θ ∂ν = 1)
    (x : 𝒳) (hevidence : Integrable (joint x))
    (b : ℝ → ℝ) (hbPos : ∀ r, 0 < b r) (hbSmooth : ContDiff ℝ 2 b)
    (T : ℝ) (hT : 0 < T)
    (hZ : T = 1 ∨ Integrable (fun θ => (posterior joint x θ) ^ (1 / T)))
    (P : Parameters M → Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Parameters M) (κ : ℝ≥0 → Kernel (Parameters M) (Parameters M))
    (hdynamics : IsSamplingDynamics prior likelihood x b T P F X κ) :
    (0 < ∫ θ, joint x θ) ∧
    (Integrable (posterior joint x) ∧ (∫ θ, posterior joint x θ = 1)) ∧
    (Integrable (fun θ => (posterior joint x θ) ^ (1 / T)) ∧
      0 < normalizer (posterior joint x) T) ∧
    IsProbabilityMeasure (temperedLaw (posterior joint x) T) ∧
    (∀ t, (κ t).Invariant (temperedLaw (posterior joint x) T)) ∧
    (∀ μ : Measure (Parameters M), IsProbabilityMeasure μ →
      (∀ t, (κ t).Invariant μ) → μ = temperedLaw (posterior joint x) T) ∧
    (T = 1 → (∃ c : ℝ, ∀ r, b r = c) →
      normalizer (posterior joint x) T = 1 ∧
      temperedDensity (posterior joint x) T = posterior joint x ∧
      temperedLaw (posterior joint x) T =
        volume.withDensity (fun θ => ENNReal.ofReal (posterior joint x θ))) ∧
    (∀ U : ℝ, T ≤ U →
      Integrable (fun θ => (posterior joint x θ) ^ (1 / U)) →
      ∀ θ η : Parameters M, posterior joint x η ≤ posterior joint x θ →
        1 ≤ temperedDensity (posterior joint x) U θ /
          temperedDensity (posterior joint x) U η ∧
        temperedDensity (posterior joint x) U θ / temperedDensity (posterior joint x) U η ≤
          temperedDensity (posterior joint x) T θ / temperedDensity (posterior joint x) T η)

end WantedExt.Biology.SynapticSamplingWanted
