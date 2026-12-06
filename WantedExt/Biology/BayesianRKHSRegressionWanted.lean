/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.BayesianRKHSRegressionWanted

open Matrix MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open scoped Topology

/-- Average squared marker distance; the model requires `p > 0`. -/
noncomputable def markerDistance (p : ℕ) (a b : Fin p → ℝ) : ℝ :=
  (∑ k, (a k - b k) ^ 2) / p

/-- Gaussian marker kernel with bandwidth `h`, normalized by the number of markers. -/
noncomputable def gaussianKernel (p : ℕ) (h : ℝ) (a b : Fin p → ℝ) : ℝ :=
  Real.exp (-h * markerDistance p a b)

/-- Sampled kernel matrix for the individuals' marker vectors. -/
def kernelMatrix {n p : ℕ} (K : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (x i) (x j)

/-- Scaled inverse-chi-square law with degrees of freedom `ν` and scale `s²`:
`ν s² / Q`, where `Q ~ Gamma(ν/2, rate = 1/2) = chi-square(ν)`.
Both parameters must be positive. -/
noncomputable def scaledInvChiSquare (ν s2 : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (1 / 2)).map (fun q => ν * s2 / q)

/-- Parameters `(μ, σ²_u, σ²_ε)`. -/
abbrev Parameters := ℝ × (ℝ × ℝ)

/-- Random effects and residuals `(u, ε)`. -/
abbrev Effects (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Lebesgue (flat, improper) intercept prior, independent of the two variance priors. -/
noncomputable def parameterPrior (νu su2 νε sε2 : ℝ) : Measure Parameters :=
  (volume : Measure ℝ).prod
    ((scaledInvChiSquare νu su2).prod (scaledInvChiSquare νε sε2))

/-- Independent centered Gaussian effects with covariance `σ²_u K` and `σ²_ε I`.
The same expression is the animal model for pedigree `K` and genomic BLUP for genomic `K`. -/
noncomputable def effectsLaw {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σu2 σε2 : ℝ) : Measure (Effects n) :=
  (multivariateGaussian 0 (σu2 • K)).prod
    (multivariateGaussian 0 (σε2 • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- Intercept-only mixed-model design `1 μ`. -/
noncomputable def intercept (n : ℕ) (μ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  toEuclideanLin (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℝ))
    (WithLp.toLp 2 (fun (_ : Unit) => μ))

/-- Response `y = 1 μ + I u + ε`, with identity random-effect design. -/
noncomputable def response (n : ℕ) (z : Parameters × Effects n) :
    EuclideanSpace ℝ (Fin n) :=
  intercept n z.1.1 + toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) z.2.1 + z.2.2

/-- An empirical off-diagonal median: at least half the ordered off-diagonal entries lie
on either side. Nonemptiness excludes samples with fewer than two individuals. -/
noncomputable def offDiagonalMedian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ) : Prop := by
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)
  exact s.Nonempty ∧ s.card ≤ 2 * (s.filter (fun ij => A ij.1 ij.2 ≤ m)).card ∧
    s.card ≤ 2 * (s.filter (fun ij => m ≤ A ij.1 ij.2)).card

/-- **Bayesian RKHS regression and its Gaussian kernel.** Construct a measurable conditional
law of independent `u ~ N(0, σ²_u K)` and `ε ~ N(0, σ²_ε I)` and the hierarchical response
`y = 1 μ + u + ε`. The joint prior is `parameterPrior.compProd κ`: the intercept has the
improper Lebesgue prior, and the variances have independent scaled inverse-chi-square priors
with positive degrees of freedom and scales. No probability-measure assumption is made on the
flat joint prior. The response marginal uses the existing mixed-model covariance `phenCov`.
Replacing `K` by a pedigree relationship matrix gives the animal model; replacing it by a
genomic relationship matrix gives genomic BLUP. These are interpretive matrix substitutions,
not claims that arbitrary relationship matrices arise from the sampled marker kernel.

The Gaussian kernel is positive semidefinite for `p > 0`, `h > 0`, and decreases with bandwidth.
As `h` tends to zero it tends to the all-ones matrix, whose random effect shares the intercept
direction. As `h` tends to infinity its off-diagonal entries tend to zero for distinct marker
vectors, giving the identity matrix for an injective sample; its covariance then shares the
residual covariance's form. Repeated marker vectors are allowed in the model, but excluded from
that identity-limit claim. If `M > 0` is an off-diagonal median of the average squared marker
distances, bandwidths `{1/5, 1, 5}/M` give median kernel entries `{exp(-1/5), exp(-1), exp(-5)}`.

Source: P. Pérez and G. de los Campos, "Genome-Wide Regression and Prediction with the BGLR
Statistical Package", Genetics (2014), Equation (2), Example 4, and the Gaussian-process section,
https://doi.org/10.1534/genetics.114.164442. Positive hyperparameters, nonempty median samples,
and distinct vectors for the identity limit make the standard conditions explicit. -/
public def_wanted bayesianRKHSRegression (n p : ℕ) (hp : 0 < p)
    (x : Fin n → Fin p → ℝ) (K : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (hK : IsPosDefKernel K) (νu su2 νε sε2 : ℝ)
    (hνu : 0 < νu) (hsu2 : 0 < su2) (hνε : 0 < νε) (hsε2 : 0 < sε2) :
    { κ : Kernel Parameters (Effects n) //
      IsMarkovKernel κ ∧
      (∀ (μ σu2 σε2 : ℝ), 0 < σu2 → 0 < σε2 →
        κ (μ, σu2, σε2) = effectsLaw (kernelMatrix K x) σu2 σε2) ∧
      ((parameterPrior νu su2 νε sε2).compProd κ).map (response n) =
        (parameterPrior νu su2 νε sε2).bind (fun θ =>
          multivariateGaussian (intercept n θ.1)
            (phenCov (1 : Matrix (Fin n) (Fin n) ℝ)
              (θ.2.1 • kernelMatrix K x) (θ.2.2 • 1))) ∧
      (∀ h : ℝ, 0 < h → IsPosDefKernel (gaussianKernel p h)) ∧
      (∀ (a b : Fin p → ℝ) (h₁ h₂ : ℝ), 0 < h₁ → h₁ ≤ h₂ →
        gaussianKernel p h₂ a b ≤ gaussianKernel p h₁ a b) ∧
      (∀ a b : Fin p → ℝ,
        Tendsto (fun h => gaussianKernel p h a b) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ a b : Fin p → ℝ, a ≠ b →
        Tendsto (fun h => gaussianKernel p h a b) atTop (𝓝 0)) ∧
      (∀ M : ℝ, 0 < M → offDiagonalMedian (kernelMatrix (markerDistance p) x) M →
        ∀ c ∈ ({(1 / 5 : ℝ), 1, 5} : Set ℝ),
          offDiagonalMedian (kernelMatrix (gaussianKernel p (c / M)) x) (Real.exp (-c))) }

end WantedExt.Biology.BayesianRKHSRegressionWanted
