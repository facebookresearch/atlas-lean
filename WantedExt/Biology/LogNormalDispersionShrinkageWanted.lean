/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.HasLaw

/-!
# Log-normal empirical-Bayes shrinkage of RNA-seq dispersion
-/

@[expose] public section

namespace WantedExt.Biology.LogNormalDispersionShrinkageWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Gamma biological expression, with mean `μ`, dispersion `φ`, shape `1 / φ`
and rate `1 / (μ * φ)`. Its probability interpretation requires `μ > 0` and `φ > 0`. -/
noncomputable def expressionLaw (μ φ : ℝ) : Measure ℝ :=
  gammaMeasure (1 / φ) (1 / (μ * φ))

/-- Mix Poisson counts of rate `s * θ` over the biological expression law.
The zero-mean branch permits plug-in estimates of zero. -/
noncomputable def countLaw (s μ φ : ℝ) : Measure ℕ :=
  if μ = 0 then poissonMeasure 0
  else (expressionLaw μ φ).bind fun θ => poissonMeasure (Real.toNNReal (s * θ))

/-- Negative-binomial mass in mean and dispersion coordinates; `ν = 0` gives
a point mass at zero when `φ > 0`. The exponent `y` is a natural-number power. -/
noncomputable def countMass (ν φ : ℝ) (y : ℕ) : ℝ :=
  Real.Gamma ((y : ℝ) + 1 / φ) / (Real.Gamma (1 / φ) * (y.factorial : ℝ)) *
    (1 / (1 + ν * φ)) ^ (1 / φ) * (ν * φ / (1 + ν * φ)) ^ y

/-- Exponentiating a Gaussian of variance `v` gives the dispersion prior. -/
noncomputable def dispersionPrior (m : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal m v).map Real.exp

/-- Density with respect to dispersion, including the `1 / φ` Jacobian. -/
noncomputable def dispersionPriorDensity (m : ℝ) (v : ℝ≥0) (φ : ℝ) : ℝ :=
  if 0 < φ then gaussianPDFReal m v (Real.log φ) / φ else 0

/-- The independent-count likelihood conditional on the sample means. -/
noncomputable def countLikelihood {n : ℕ} (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (φ : ℝ) : ℝ := ∏ i, countMass (ν i) φ (y i)

/-- Bayes' density, normalized with respect to Lebesgue measure on positive dispersions. -/
noncomputable def posteriorDensity {n : ℕ} (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (m : ℝ) (v : ℝ≥0) (φ : ℝ) : ℝ :=
  dispersionPriorDensity m v φ * countLikelihood y ν φ /
    ∫ ψ, dispersionPriorDensity m v ψ * countLikelihood y ν ψ

/-- The part of the log likelihood depending on dispersion. -/
noncomputable def pseudoLogLikelihood {n : ℕ} (y : Fin n → ℕ) (ν : Fin n → ℝ)
    (φ : ℝ) : ℝ :=
  ∑ i, (Real.log (Real.Gamma ((y i : ℝ) + 1 / φ)) -
    Real.log (Real.Gamma (1 / φ)) -
    ((y i : ℝ) + 1 / φ) * Real.log (1 + ν i * φ) + (y i : ℝ) * Real.log φ)

/-- The penalty for a posterior mode in dispersion coordinates. -/
noncomputable def dispersionPenalty (m : ℝ) (v : ℝ≥0) (φ : ℝ) : ℝ :=
  (Real.log φ - m) ^ 2 / (2 * (v : ℝ)) + Real.log φ

/-- Samples in a treatment group. -/
def groupSamples {n K : ℕ} (k : Fin n → Fin K) (a : Fin K) : Finset (Fin n) :=
  Finset.univ.filter fun i => k i = a

/-- Normalized arithmetic group mean, with group size given by `groupSamples`. -/
noncomputable def groupMean {n K : ℕ} (y : Fin n → ℕ) (s : Fin n → ℝ)
    (k : Fin n → Fin K) (a : Fin K) : ℝ :=
  (∑ i ∈ groupSamples k a, (y i : ℝ) / s i) / (groupSamples k a).card

/-- Plug-in marginal sample means. -/
noncomputable def fittedMeans {n K : ℕ} (y : Fin n → ℕ) (s : Fin n → ℝ)
    (k : Fin n → Fin K) : Fin n → ℝ :=
  fun i => s i * groupMean y s k (k i)

/-- A convention-independent empirical quantile relation. A quantile routine is an
input: no interpolation or tie-breaking convention is prescribed here. -/
noncomputable def IsEmpiricalQuantile {G : ℕ} (z : Fin G → ℝ) (p q : ℝ) : Prop := by
  classical
  exact p * G ≤ (Finset.univ.filter fun g => z g ≤ q).card ∧
    (1 - p) * G ≤ (Finset.univ.filter fun g => q ≤ z g).card

/-- The robust IQR-based variance, using the supplied empirical quantile routine. -/
noncomputable def robustVariance {G : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ) (z : Fin G → ℝ) : ℝ :=
  ((Q G z (3 / 4) - Q G z (1 / 4)) / 1.349) ^ 2

/-- Average the same robust variance over realized pseudo-datasets. The supplied
`crudeLog` computes crude method-of-moments log-dispersions on both real and simulated
counts; its formula is intentionally an input because it is not specified here. -/
noncomputable def samplingNoise {G n B : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (crudeLog : (Fin G → Fin n → ℕ) → Fin G → ℝ)
    (pseudo : Fin B → Fin G → Fin n → ℕ) : ℝ :=
  (∑ b, robustVariance Q (crudeLog (pseudo b))) / B

/-- Subtract simulation noise from robust across-gene variation, with floor `0.01`.
Ordinary sample variance is not used. -/
noncomputable def priorVarianceEstimate {G : ℕ}
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ) (z : Fin G → ℝ) (noise : ℝ) : ℝ≥0 :=
  Real.toNNReal (max (robustVariance Q z - noise) 0.01)

/-- An independent-count instance of simulation at common dispersion `exp m`.
The nonnegative pseudo-dataset means are supplied; no rule for choosing them is imposed. -/
noncomputable def pseudoExperiment {G n B : ℕ}
    (pseudoMeans : Fin B → Fin G → Fin n → ℝ≥0) (m : ℝ) :
    Measure (Fin B → Fin G → Fin n → ℕ) :=
  Measure.pi fun b => Measure.pi fun g => Measure.pi fun i =>
    countLaw 1 (pseudoMeans b g i) (Real.exp m)

/-- Estimated variance of an arithmetic group mean when all normalization factors are one. -/
noncomputable def unnormalizedMeanVariance (μ φ : ℝ) (N : ℕ) : ℝ :=
  (μ + φ * μ ^ 2) / N

/-- Two-group Wald statistic using the supplied estimated variances. -/
noncomputable def waldStatistic (μ₁ μ₂ V₁ V₂ : ℝ) : ℝ :=
  (μ₁ - μ₂) / Real.sqrt (V₁ + V₂)

/-- Wald statistic without normalization, using the estimated dispersion. -/
noncomputable def twoGroupWald {n K : ℕ} (y : Fin n → ℕ)
    (k : Fin n → Fin K) (d : ℝ) (a b : Fin K) : ℝ :=
  waldStatistic (groupMean y (fun _ => 1) k a) (groupMean y (fun _ => 1) k b)
    (unnormalizedMeanVariance (groupMean y (fun _ => 1) k a) d (groupSamples k a).card)
    (unnormalizedMeanVariance (groupMean y (fun _ => 1) k b) d (groupSamples k b).card)

/-- Local false discovery rate from an empirically fitted null density `f₀`, overall
density `f`, and null fraction `π₀`; its interpretation requires `f t > 0`.
The fitting procedure and a significance threshold are supplied externally. -/
noncomputable def empiricalLocalFDR (π₀ : ℝ) (f₀ f : ℝ → ℝ) (t : ℝ) : ℝ :=
  π₀ * f₀ t / f t

/-- Log-normal empirical-Bayes dispersion shrinkage for independent RNA-seq counts.
The Gamma law is parameterized by shape and rate, the log-normal prior has positive
variance, sample factors and biological means are positive, and each treatment group
is nonempty. Finitely many genes and a positive number of pseudo-datasets are used.

The statement records the negative-binomial marginal law, biological squared coefficient
of variation, log-normal density, conditional log posterior up to a dispersion-independent
constant, and existence of positive plug-in posterior modes with the equivalent penalty.
The prior location is the empirical median of supplied crude method-of-moments log-dispersions;
the robust variance subtracts the same IQR statistic averaged over pseudo-datasets drawn
from `pseudoExperiment`, which uses common dispersion `exp mHat` and supplied nonnegative
means. `hpseudo` ties the pseudo-dataset random variable to this law; the noise correction
and modes are asserted almost surely. This is an independent-count simulation instance rather
than a prescribed simulation
recipe. Quantile conventions and the crude estimator are supplied inputs.

The qualitative low-count motivation is represented by the exact zero-count instance:
a gene with all counts zero has posterior mode `exp (mHat - vHat)`. No quantitative comparison
between distinct positive-count genes is asserted. The last clauses record the two-group
Wald formula and the empirical-null local FDR definition, without imposing a normal null.

Source: H. Wu, C. Wang and Z. Wu, "A new shrinkage estimator for dispersion improves
differential expression detection in RNA-seq data", Biostatistics (2013), Sections 3–4,
especially Eq. (4.1), https://doi.org/10.1093/biostatistics/kxs033. -/
theorem_wanted log_normal_empirical_bayes_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G n K B : ℕ) (hG : 0 < G) (hB : 0 < B)
    (y : Fin G → Fin n → ℕ) (s : Fin n → ℝ) (k : Fin n → Fin K)
    (hs : ∀ i, 0 < s i) (hgroups : ∀ a, (groupSamples k a).Nonempty)
    (μ : Fin G → Fin K → ℝ) (φ : Fin G → ℝ)
    (hμ : ∀ g a, 0 < μ g a) (hφ : ∀ g, 0 < φ g)
    (m₀ : ℝ) (v₀ : ℝ≥0) (hv₀ : 0 < v₀)
    (Q : (j : ℕ) → (Fin j → ℝ) → ℝ → ℝ)
    (hQ : ∀ (j : ℕ) (z : Fin j → ℝ) (p : ℝ),
      0 < j → 0 < p → p < 1 → IsEmpiricalQuantile z p (Q j z p))
    (crudeLog : (Fin G → Fin n → ℕ) → Fin G → ℝ)
    (pseudoMeans : Fin B → Fin G → Fin n → ℝ≥0)
    (pseudo : Ω → Fin B → Fin G → Fin n → ℕ)
    (hpseudo : HasLaw pseudo (pseudoExperiment pseudoMeans (Q G (crudeLog y) (1 / 2))) P) :
    ∀ᵐ ω ∂P,
    let z := crudeLog y
    let mHat := Q G z (1 / 2)
    let noise := samplingNoise Q crudeLog (pseudo ω)
    let vHat := priorVarianceEstimate Q z noise
    (∀ g i,
      IsProbabilityMeasure (countLaw (s i) (μ g (k i)) (φ g)) ∧
      (∀ r : ℕ, (countLaw (s i) (μ g (k i)) (φ g)).real {r} =
        countMass (μ g (k i) * s i) (φ g) r) ∧
      (∫ r, (r : ℝ) ∂countLaw (s i) (μ g (k i)) (φ g)) = μ g (k i) * s i ∧
      variance (fun r : ℕ => (r : ℝ)) (countLaw (s i) (μ g (k i)) (φ g)) =
        μ g (k i) * s i + φ g * (μ g (k i) * s i) ^ 2 ∧
      (∫ θ, θ ∂expressionLaw (μ g (k i)) (φ g)) = μ g (k i) ∧
      variance (fun θ : ℝ => θ) (expressionLaw (μ g (k i)) (φ g)) /
        (μ g (k i)) ^ 2 = φ g) ∧
    (dispersionPrior m₀ v₀).map Real.log = gaussianReal m₀ v₀ ∧
    dispersionPrior m₀ v₀ = volume.withDensity
      (fun ψ => ENNReal.ofReal (dispersionPriorDensity m₀ v₀ ψ)) ∧
    IsEmpiricalQuantile z (1 / 2) mHat ∧
    (vHat : ℝ) = max (((Q G z (3 / 4) - Q G z (1 / 4)) / 1.349) ^ 2 -
      (∑ b, robustVariance Q (crudeLog (pseudo ω b))) / B) 0.01 ∧
    IsProbabilityMeasure (pseudoExperiment pseudoMeans mHat) ∧
    (∀ (r : Fin n → ℕ) (ν : Fin n → ℝ),
      (∀ i, 0 ≤ ν i) → (∀ i, r i ≠ 0 → 0 < ν i) →
      IsProbabilityMeasure (volume.withDensity
        (fun ψ => ENNReal.ofReal (posteriorDensity r ν m₀ v₀ ψ))) ∧
      ∃ C : ℝ, ∀ ψ, 0 < ψ →
        Real.log (posteriorDensity r ν m₀ v₀ ψ) =
          pseudoLogLikelihood r ν ψ - dispersionPenalty m₀ v₀ ψ + C) ∧
    (∃ φMode : Fin G → ℝ, ∀ g,
      0 < φMode g ∧
      IsMaxOn (posteriorDensity (y g) (fittedMeans (y g) s k) mHat vHat)
        (Set.Ioi 0) (φMode g) ∧
      IsMaxOn (fun ψ => pseudoLogLikelihood (y g) (fittedMeans (y g) s k) ψ -
        dispersionPenalty mHat vHat ψ) (Set.Ioi 0) (φMode g) ∧
      ((∀ i, y g i = 0) → φMode g = Real.exp (mHat - (vHat : ℝ))) ∧
      (∀ (a b : Fin K), a ≠ b → (∀ i, s i = 1) →
        twoGroupWald (y g) k (φMode g) a b =
          (groupMean (y g) s k a - groupMean (y g) s k b) /
            Real.sqrt ((groupMean (y g) s k a +
              φMode g * groupMean (y g) s k a ^ 2) / (groupSamples k a).card +
              (groupMean (y g) s k b +
              φMode g * groupMean (y g) s k b ^ 2) / (groupSamples k b).card)) ∧
      (∀ (a b : Fin K) (π₀ : ℝ) (f₀ f : ℝ → ℝ),
        empiricalLocalFDR π₀ f₀ f (twoGroupWald (y g) k (φMode g) a b) =
          π₀ * f₀ (twoGroupWald (y g) k (φMode g) a b) /
            f (twoGroupWald (y g) k (φMode g) a b)))

end WantedExt.Biology.LogNormalDispersionShrinkageWanted
