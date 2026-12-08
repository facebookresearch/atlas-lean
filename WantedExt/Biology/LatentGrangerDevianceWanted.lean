/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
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

/-- Score coordinates and Hessian entries are actual Fréchet derivatives of the likelihood. -/
noncomputable def likelihoodScore {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ := by
  classical
  exact fun a => fderiv ℝ ℓ θ (Pi.single a 1)

noncomputable def likelihoodHessian {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ := by
  classical
  exact fun a b => fderiv ℝ (fun η => likelihoodScore ℓ η a) θ (Pi.single b 1)

/-- The empirical regularization bias is minus score-transpose times inverse Hessian times score.
Matrix inversion is totalized; the local information hypothesis ensures asymptotic
nonsingularity. -/
noncomputable def regularizationBias {ι : Type*} [Fintype ι]
    (ℓ : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ := by
  classical
  exact - dotProduct (likelihoodScore ℓ θ)
      ((likelihoodHessian ℓ θ)⁻¹.mulVec (likelihoodScore ℓ θ))

/-- The reduced bias uses derivatives in the free nuisance coordinates. -/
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

/-- The observation likelihood after integrating out the latent source trajectory. -/
noncomputable def observationLogLikelihood (s : Specification) {Ω : Type*}
    (p : (T : ℕ) → Parameter s → (Fin T → Sensor s) → ℝ)
    (Y : ℤ → Ω → Sensor s) (T : ℕ) (ω : Ω) (θ : Parameter s) : ℝ :=
  Real.log (p T θ (fun t => Y (t.val + 1) ω))

/-- The Gaussian latent VAR model. The noise sequences are independent of each other and each
is i.i.d.; all component means are zero. `R` is fixed, whereas `Q` is diagonal and parametrized.
The two equations are required on the integer-time realization. -/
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

/-- A finite-dimensional local asymptotic quadratic experiment. The score has Gaussian limit
with covariance `I = L Lᵀ` and local-alternative mean `I (0,δ)`. Uniform likelihood, score and
Hessian expansions hold on every bounded root-sample-size neighborhood, and both fits are tight.
These are sufficient regularity conditions, not hypotheses asserting a deviance limit. -/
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

/-- Prediction-error variance ratio, with positive variances in its statistical use. -/
noncomputable def grangerCausality (fullVariance reducedVariance : ℝ) : ℝ :=
  Real.log (reducedVariance / fullVariance)

/-- The empirical noncentrality from `L > 0` independent trials. -/
noncomputable def estimatedNoncentrality {L : ℕ} (D : Fin L → ℝ) (d : ℕ) : ℝ :=
  max ((∑ l, D l) / L - d) 0

/-- Central chi-square quantile at `1 - α`, used for `d > 0` and `0 < α < 1`. -/
noncomputable def criticalValue (d : ℕ) (α : ℝ) : ℝ :=
  sInf {x : ℝ | 1 - α ≤ cdf (chiSquareMeasure d) x}

noncomputable def declaresLink (d : ℕ) (α D : ℝ) : Prop :=
  criticalValue d α < D

/-- The plug-in noncentral-CDF false-negative rate. -/
noncomputable def falseNegativeRate (d : ℕ) (νhat α : ℝ) : ℝ :=
  cdf (noncentralChiSquare d νhat) (criticalValue d α)

/-- Benjamini–Yekutieli step-up cutoff for `m = M(M - 1)` increasingly sorted p-values,
at FDR level `q`. Its harmonic correction accommodates arbitrary dependence.
FDR control additionally requires valid true-null p-values; an asymptotic marginal
chi-square limit alone is not a finite-sample validity assertion. -/
noncomputable def byCutoff {m : ℕ} (orderedP : Fin m → ℝ) (q : ℝ) : ℝ :=
  sSup (insert 0 {c : ℝ | ∃ k : Fin m,
    c = (k.val + 1 : ℝ) * q / ((m : ℝ) * ∑ a : Fin m, 1 / (a.val + 1 : ℝ)) ∧
    orderedP k ≤ c})

/-- **De-biased deviance for latent Granger causality.** For positive component and lag counts,
a distinct directed pair, an interior reduced-model parameter, and an identifiable positive
Fisher information, the statistic `2(ℓf - ℓr) - Br + Bf` tends under the null to `χ²(Kr²)`.
Under the contiguous alternatives with cross-coefficients `δ/√T`, it tends to the noncentral
chi-square law with the same degree and noncentrality
`δᵀ (I11 - I10 I00⁻¹ I01) δ`.

The likelihood is the marginal sensor likelihood of the stated Gaussian state-space model;
the full and reduced fits lie in the open parameter set and maximize the likelihood with an
ℓ₁ penalty on VAR coefficients on events whose probabilities tend to one under each fixed
local alternative. The unknown positive diagonal process variances are nuisance parameters
in both fits. The regularity conditions are made explicit as local score normality, uniform
likelihood/score/Hessian expansions, and root-sample-size tightness of both fits. This states
the result in that regular fixed-dimensional regime; it makes no claim for arbitrary penalty
sequences or singular, unidentifiable models. Degrees are positive because the existing central
chi-square measure at degree zero is the zero measure.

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
