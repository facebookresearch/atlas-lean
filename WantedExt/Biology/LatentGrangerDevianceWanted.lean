/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.LikelihoodNewton
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section

namespace WantedExt.Biology.LatentGrangerDevianceWanted

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal Topology BigOperators

structure Specification where
  patches : ℕ
  components : ℕ
  lags : ℕ
  sensors : ℕ
  target : Fin patches
  source : Fin patches

abbrev Source (s : Specification) := Fin s.patches × Fin s.components
abbrev Sensor (s : Specification) := Fin s.sensors → ℝ
abbrev Link (s : Specification) := Fin s.lags × Fin s.components × Fin s.components
abbrev Coefficient (s : Specification) := Fin s.lags × Source s × Source s
abbrev FreeCoefficient (s : Specification) :=
  {a : Coefficient s // ¬ (a.2.1.1 = s.target ∧ a.2.2.1 = s.source)}
abbrev Nuisance (s : Specification) := FreeCoefficient s ⊕ Source s
abbrev Index (s : Specification) := Nuisance s ⊕ Link s
abbrev Parameter (s : Specification) := Index s → ℝ

/-- The VAR coefficients, with precisely the source-to-target block in `Link s`;
all other VAR coefficients and the diagonal process variances are nuisance coordinates. -/
noncomputable def varMatrix (s : Specification) (θ : Parameter s) (k : Fin s.lags) :
    Matrix (Source s) (Source s) ℝ := by
  classical
  exact fun a b => if h : a.1 = s.target ∧ b.1 = s.source then
    θ (.inr (k, a.2, b.2)) else θ (.inl (.inl ⟨(k, a, b), h⟩))

noncomputable def processCovariance (s : Specification) (θ : Parameter s) :
    Matrix (Source s) (Source s) ℝ :=
  Matrix.diagonal fun a => θ (.inl (.inr a))

noncomputable def localParameter (s : Specification) (θ₀ : Nuisance s → ℝ)
    (δ : Link s → ℝ) (T : ℕ) : Parameter s :=
  Sum.elim θ₀ (fun a => δ a / Real.sqrt T)

def reducedParameter (s : Specification) (θ₀ : Nuisance s → ℝ) : Parameter s :=
  Sum.elim θ₀ 0

def degrees (s : Specification) : ℕ := s.lags * s.components ^ 2

def fullVARCount (s : Specification) : ℕ :=
  s.lags * (s.components * s.patches) ^ 2

def reducedVARCount (s : Specification) : ℕ := fullVARCount s - degrees s

noncomputable def varPenalty (s : Specification) (θ : Parameter s) : ℝ :=
  ∑ a : Coefficient s, |varMatrix s θ a.1 a.2.1 a.2.2|

/-- The score of a function `ℓ` at a point `θ`: its coordinate `a` is the Fréchet derivative of `ℓ`
at `θ` applied to the unit vector $e_a$ with entry $1$ in coordinate `a` (`Pi.single`), the partial
derivative in coordinate `a` ($0$ where `ℓ` is not differentiable). -/
noncomputable def likelihoodScore {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ := by
  classical
  exact ProbabilityTheory.LikelihoodNewton.score ℓ θ

noncomputable def likelihoodHessian {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact ProbabilityTheory.LikelihoodNewton.scoreHessian ℓ θ

/-- The empirical regularization bias is minus score-transpose times inverse Hessian times score.
Matrix inversion is totalized; the local information hypothesis ensures asymptotic
nonsingularity. -/
noncomputable def regularizationBias {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ := by
  classical
  exact -ProbabilityTheory.LikelihoodNewton.fitBias ℓ θ

/-- For a specification `s` and a log-likelihood `ℓ`, the de-biased deviance difference
$2(\ell(\theta_f) - \ell(\theta_r)) - B_r + B_f$ of a full-model parameter $\theta_f$ (`θf`) and a
reduced-model parameter $\theta_r$ (`θr`), given by its nuisance coordinates with the
cross-coefficients from `s.source` to `s.target` set to zero: $B_f$ is the regularization bias of
`ℓ` at `θf`, and the reduced bias $B_r$ is the regularization bias at `θr` of `ℓ` restricted to the
reduced model, so it uses derivatives in the free nuisance coordinates. -/
noncomputable def debiasedDeviance (s : Specification) (ℓ : Parameter s → ℝ)
    (θf : Parameter s) (θr : Nuisance s → ℝ) : ℝ := by
  classical
  exact 2 * (ℓ θf - ℓ (reducedParameter s θr)) -
    regularizationBias (fun η => ℓ (reducedParameter s η)) θr +
    regularizationBias ℓ θf

noncomputable def efficientInformation (s : Specification)
    (I : Matrix (Index s) (Index s) ℝ) : Matrix (Link s) (Link s) ℝ := by
  classical
  exact I.submatrix Sum.inr Sum.inr -
    I.submatrix Sum.inr Sum.inl * (I.submatrix Sum.inl Sum.inl)⁻¹ *
      I.submatrix Sum.inl Sum.inr

noncomputable def noncentrality (s : Specification)
    (I : Matrix (Index s) (Index s) ℝ) (δ : Link s → ℝ) : ℝ :=
  dotProduct δ ((efficientInformation s I).mulVec δ)

/-- Independent standard normal coordinates. -/
noncomputable def standardNormals (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (standardNormals ι) := by
  unfold standardNormals
  infer_instance

/-- The noncentral chi-square law with positive degree `d` and nonnegative noncentrality `ν`:
the sum of squares of independent unit-variance normals with mean vector `(√ν, 0, …, 0)`. -/
noncomputable def noncentralChiSquare (d : ℕ) (ν : ℝ) : Measure ℝ :=
  (standardNormals (Fin d)).map fun z =>
    ∑ a, (z a + if a.val = 0 then Real.sqrt ν else 0) ^ 2

/-- For a family $p$ of densities, sensor observations $Y_1, Y_2, \dots$ and a horizon $T$, the
log-likelihood $\log p_T(\theta; Y_1, \dots, Y_T)$ of a parameter $\theta$ at the first $T$ sensor
observations; when $p_T(\theta; \cdot)$ is the density of the law of $(Y_1, \dots, Y_T)$, which
integrates out the latent source trajectory, it is the observation log-likelihood. -/
noncomputable def observationLogLikelihood (s : Specification) {Ω : Type*}
    (p : (T : ℕ) → Parameter s → (Fin T → Sensor s) → ℝ)
    (Y : ℤ → Ω → Sensor s) (T : ℕ) (ω : Ω) (θ : Parameter s) : ℝ :=
  Real.log (p T θ (fun t => Y (t.val + 1) ω))

/-- The Gaussian latent VAR model, for a parameter set $U$, laws $P_\theta$ and an observation-noise
covariance $R$: for every parameter $\theta \in U$ under the law $P_\theta$, the process variances
(the diagonal of the process-noise covariance $Q$) are positive; the noise sequences are independent
of each other and each is i.i.d. Gaussian; all component means are zero; the observation noise has
second moments $R$ and the process noise has second moments $Q$. $R$ is fixed, whereas $Q$ is
diagonal and parametrized. The two equations are required almost surely at every integer time. -/
def IsStateSpaceModel (s : Specification) {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameter s → Measure Ω) (U : Set (Parameter s))
    (Y : ℤ → Ω → Sensor s)
    (X w : Parameter s → ℤ → Ω → (Source s → ℝ))
    (n : Parameter s → ℤ → Ω → Sensor s)
    (C : Matrix (Fin s.sensors) (Source s) ℝ)
    (R : Matrix (Fin s.sensors) (Fin s.sensors) ℝ) : Prop :=
  ∀ θ ∈ U,
    (∀ a, 0 < θ (.inl (.inr a))) ∧
    iIndepFun (n θ) (P θ) ∧ iIndepFun (w θ) (P θ) ∧
    IndepFun (fun ω t => n θ t ω) (fun ω t => w θ t ω) (P θ) ∧
    (∀ t, IdentDistrib (n θ t) (n θ 0) (P θ) (P θ) ∧
      IdentDistrib (w θ t) (w θ 0) (P θ) (P θ) ∧
      HasGaussianLaw (n θ t) (P θ) ∧ HasGaussianLaw (w θ t) (P θ) ∧
      (∀ a, (∫ ω, n θ t ω a ∂P θ) = 0) ∧
      (∀ a, (∫ ω, w θ t ω a ∂P θ) = 0) ∧
      (∀ a b, (∫ ω, n θ t ω a * n θ t ω b ∂P θ) = R a b) ∧
      (∀ a b, (∫ ω, w θ t ω a * w θ t ω b ∂P θ) =
        processCovariance s θ a b) ∧
      (∀ᵐ ω ∂P θ, Y t ω = C.mulVec (X θ t ω) + n θ t ω ∧
        X θ t ω = (∑ k, (varMatrix s θ k).mulVec
          (X θ (t - (k.val + 1)) ω)) + w θ t ω))

/-- For laws $P_\theta$, log-likelihoods `ℓ`, a nuisance point $\theta_0$, matrices $I$ and $L$,
fits `θf` and `θr` and a local direction $\delta$: a finite-dimensional local asymptotic quadratic
experiment at $\theta^* = (\theta_0, 0)$, under the local alternatives
$P_{(\theta_0, \delta/\sqrt{T})}$ at sample size $T$: the log-likelihood, its score and its Hessian
are jointly measurable and both fits are measurable; the root-sample-size-scaled score at $\theta^*$
converges in distribution to $L Z + I (0, \delta)$ with $Z$ standard normal; uniform likelihood,
score and Hessian expansions with matrix $I$ hold in probability on every bounded root-sample-size
neighborhood of $\theta^*$; and both fits are root-sample-size tight. These conditions do not
themselves assert a deviance limit. -/
def IsRegularLikelihood (s : Specification) {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameter s → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (ℓ : ℕ → Ω → Parameter s → ℝ) (θ₀ : Nuisance s → ℝ)
    (I L : Matrix (Index s) (Index s) ℝ)
    (θf : ℕ → Ω → Parameter s) (θr : ℕ → Ω → (Nuisance s → ℝ))
    (δ : Link s → ℝ) : Prop := by
  classical
  let θstar := reducedParameter s θ₀
  let μ := fun T => P (localParameter s θ₀ δ T)
  let score := fun (T : ℕ) ω => (Real.sqrt T)⁻¹ • likelihoodScore (ℓ T ω) θstar
  exact
    (∀ T, Measurable (fun z : Ω × Parameter s => ℓ T z.1 z.2) ∧
      Measurable (fun z : Ω × Parameter s => likelihoodScore (ℓ T z.1) z.2) ∧
      Measurable (fun z : Ω × Parameter s =>
        fun a b => likelihoodHessian (ℓ T z.1) z.2 a b) ∧
      Measurable (θf T) ∧ Measurable (θr T)) ∧
    TendstoInDistribution score atTop
      (fun z => L.mulVec z + I.mulVec (Sum.elim 0 δ)) μ (standardNormals (Index s)) ∧
    IsTightMeasureSet (Set.range fun T =>
      (μ T).map (fun ω => Real.sqrt T • (θf T ω - θstar))) ∧
    IsTightMeasureSet (Set.range fun T =>
      (μ T).map (fun ω => Real.sqrt T •
        (reducedParameter s (θr T ω) - θstar))) ∧
    (∀ c ε : ℝ, 0 < c → 0 < ε →
      Tendsto (fun T => μ T {ω | ∃ θ : Parameter s,
        ‖Real.sqrt T • (θ - θstar)‖ ≤ c ∧
        (|ℓ T ω θ - ℓ T ω θstar - dotProduct (score T ω)
            (Real.sqrt T • (θ - θstar)) +
            dotProduct (Real.sqrt T • (θ - θstar))
              (I.mulVec (Real.sqrt T • (θ - θstar))) / 2| > ε ∨
          ‖(Real.sqrt T)⁻¹ • likelihoodScore (ℓ T ω) θ - score T ω +
            I.mulVec (Real.sqrt T • (θ - θstar))‖ > ε ∨
          ‖fun a b => (T : ℝ)⁻¹ * likelihoodHessian (ℓ T ω) θ a b + I a b‖ > ε)}) atTop (𝓝 0))

/-- The Granger-causality measure $\log(\mathrm{reducedVariance} / \mathrm{fullVariance})$ of the
prediction-error variances `reducedVariance` without and `fullVariance` with the source: the log
ratio of the two variances, with positive variances in its statistical use. -/
noncomputable def grangerCausality (fullVariance reducedVariance : ℝ) : ℝ :=
  Real.log (reducedVariance / fullVariance)

/-- The estimated noncentrality $\max((D_0 + \dots + D_{L-1})/L - d,\ 0)$ for the degree $d$, from
$L > 0$ values $D_l$ of the statistic, one from each of $L$ independent trials. -/
noncomputable def estimatedNoncentrality {L : ℕ} (D : Fin L → ℝ) (d : ℕ) : ℝ :=
  max ((∑ l, D l) / L - d) 0

/-- Central chi-square quantile at `1 - α`, used for `d > 0` and `0 < α < 1`. -/
noncomputable def criticalValue (d : ℕ) (α : ℝ) : ℝ :=
  sInf {x : ℝ | 1 - α ≤ cdf (chiSquareMeasure d) x}

noncomputable def declaresLink (d : ℕ) (α D : ℝ) : Prop :=
  criticalValue d α < D

/-- The plug-in false-negative rate: the CDF of the noncentral chi-square law with degree `d` and
noncentrality `νhat`, evaluated at the central chi-square critical value
$\mathrm{criticalValue}(d, \alpha)$ for the level $\alpha$. -/
noncomputable def falseNegativeRate (d : ℕ) (νhat α : ℝ) : ℝ :=
  cdf (noncentralChiSquare d νhat) (criticalValue d α)

/-- Benjamini–Yekutieli step-up cutoff for $m = M(M - 1)$ increasingly sorted p-values `orderedP`,
$M$ being the number of cortical patches, at FDR level $q$: the largest $(k + 1) q / (m H_m)$ over
$k < m$, with $H_m = 1 + 1/2 + \dots + 1/m$, that is at least the $(k + 1)$-th smallest p-value
$\mathrm{orderedP}(k)$, or $0$ when there is none. -/
noncomputable def byCutoff {m : ℕ} (orderedP : Fin m → ℝ) (q : ℝ) : ℝ :=
  sSup (insert 0 {c : ℝ | ∃ k : Fin m,
    c = (k.val + 1 : ℝ) * q / ((m : ℝ) * ∑ a : Fin m, 1 / (a.val + 1 : ℝ)) ∧
    orderedP k ≤ c})

/-- **De-biased deviance for latent Granger causality.** For positive component, lag and sensor
counts, a distinct directed pair, an interior reduced-model parameter, and an identifiable positive
Fisher information, the statistic `2(ℓf - ℓr) - Br + Bf` tends under the null to `χ²(Kr²)`. Under
the contiguous alternatives with cross-coefficients `δ/√T`, it tends to the noncentral chi-square
law with the same degree and noncentrality `δᵀ (I11 - I10 I00⁻¹ I01) δ`.

The likelihood is the marginal sensor likelihood of the stated Gaussian state-space model, with
positive definite observation-noise covariance `R`: for each `T` and each parameter in the open
set, the law of the first `T` observations has an everywhere positive measurable density, and
the log-likelihood is twice continuously differentiable on the open set. The full and reduced
fits lie in the open parameter set and maximize the likelihood with an ℓ₁ penalty with
nonnegative weights on VAR coefficients on events whose probabilities tend to one under each
fixed local alternative. The unknown positive diagonal process variances are nuisance parameters in
both fits. The regularity conditions are made explicit as local score normality, uniform
likelihood/score/Hessian expansions, and root-sample-size tightness of both fits. This states the
result in that regular fixed-dimensional regime; it makes no claim for arbitrary penalty sequences
or singular, unidentifiable models. Degrees are positive because the existing central chi-square
measure at degree zero is the zero measure.

Source: B. Soleimani, P. Das, I. M. D. Karunathilake, S. E. Kuchinsky, J. Z. Simon and
B. Babadi, “NLGC: Network localized Granger causality with application to MEG directional
functional connectivity analysis”, NeuroImage 260:119496 (2022), Section 4, Theorem 1 and
Appendix B, https://doi.org/10.1016/j.neuroimage.2022.119496. -/
theorem_wanted latent_granger_debiased_deviance_limits
    (s : Specification) (hK : 0 < s.lags) (hr : 0 < s.components)
    (hN : 0 < s.sensors) (hpair : s.source ≠ s.target)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameter s → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (U : Set (Parameter s)) (hU : IsOpen U) (θ₀ : Nuisance s → ℝ)
    (hinterior : reducedParameter s θ₀ ∈ U)
    (Y : ℤ → Ω → Sensor s)
    (X w : Parameter s → ℤ → Ω → (Source s → ℝ))
    (n : Parameter s → ℤ → Ω → Sensor s)
    (C : Matrix (Fin s.sensors) (Source s) ℝ)
    (R : Matrix (Fin s.sensors) (Fin s.sensors) ℝ) (hR : R.PosDef)
    (hmodel : IsStateSpaceModel s P U Y X w n C R)
    (ν : (T : ℕ) → Measure (Fin T → Sensor s))
    (p : (T : ℕ) → Parameter s → (Fin T → Sensor s) → ℝ)
    (hdensity : ∀ T θ, θ ∈ U →
      Measurable (p T θ) ∧ (∀ y, 0 < p T θ y) ∧
      (P θ).map (fun ω t => Y (t.val + 1) ω) =
        (ν T).withDensity (fun y => ENNReal.ofReal (p T θ y)))
    (hsmooth : ∀ T ω, ContDiffOn ℝ 2 (observationLogLikelihood s p Y T ω) U)
    (I L : Matrix (Index s) (Index s) ℝ) (hI : I.PosDef)
    (hfactor : I = L * L.transpose)
    (hFisher : ∀ a b, Tendsto (fun T => (∫ ω,
      likelihoodScore (observationLogLikelihood s p Y T ω) (reducedParameter s θ₀) a *
      likelihoodScore (observationLogLikelihood s p Y T ω) (reducedParameter s θ₀) b
        ∂P (reducedParameter s θ₀)) / (T : ℝ)) atTop (𝓝 (I a b)))
    (penaltyWeight : ℕ → ℝ) (hpenalty : ∀ T, 0 ≤ penaltyWeight T)
    (θf : ℕ → Ω → Parameter s) (θr : ℕ → Ω → (Nuisance s → ℝ))
    (hfit : ∀ δ : Link s → ℝ,
      Tendsto (fun T => P (localParameter s θ₀ δ T) {ω |
        θf T ω ∈ U ∧ reducedParameter s (θr T ω) ∈ U ∧
        (∀ θ ∈ U, observationLogLikelihood s p Y T ω θ - penaltyWeight T * varPenalty s θ ≤
          observationLogLikelihood s p Y T ω (θf T ω) - penaltyWeight T * varPenalty s (θf T ω)) ∧
        (∀ η, reducedParameter s η ∈ U →
          observationLogLikelihood s p Y T ω (reducedParameter s η) -
            penaltyWeight T * varPenalty s (reducedParameter s η) ≤
          observationLogLikelihood s p Y T ω (reducedParameter s (θr T ω)) -
            penaltyWeight T * varPenalty s (reducedParameter s (θr T ω)))}) atTop (𝓝 1))
    (hregular : ∀ δ, IsRegularLikelihood s P (observationLogLikelihood s p Y)
      θ₀ I L θf θr δ) :
    Fintype.card (Link s) = degrees s ∧
    Fintype.card (Coefficient s) = fullVARCount s ∧
    Fintype.card (FreeCoefficient s) = reducedVARCount s ∧
    fullVARCount s - reducedVARCount s = degrees s ∧
    (∃ hcentral : IsProbabilityMeasure (chiSquareMeasure (degrees s)),
      letI := hcentral
      TendstoInDistribution
        (fun T ω => debiasedDeviance s (observationLogLikelihood s p Y T ω)
          (θf T ω) (θr T ω)) atTop (id : ℝ → ℝ)
        (fun _ => P (reducedParameter s θ₀)) (chiSquareMeasure (degrees s))) ∧
    (∀ δ : Link s → ℝ, 0 ≤ noncentrality s I δ ∧
      ∃ hnoncentral : IsProbabilityMeasure
          (noncentralChiSquare (degrees s) (noncentrality s I δ)),
        letI := hnoncentral
        TendstoInDistribution
          (fun T ω => debiasedDeviance s (observationLogLikelihood s p Y T ω)
            (θf T ω) (θr T ω)) atTop (id : ℝ → ℝ)
          (fun T => P (localParameter s θ₀ δ T))
          (noncentralChiSquare (degrees s) (noncentrality s I δ)))

end WantedExt.Biology.LatentGrangerDevianceWanted
