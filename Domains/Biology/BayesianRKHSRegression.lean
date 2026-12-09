/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MixedModel
public import MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bayesian RKHS regression: definitions

The model objects of Bayesian RKHS regression with a Gaussian kernel: the average squared marker
distance, the Gaussian marker kernel, the kernel matrix of a sample, the scaled inverse-chi-square
law, the parameter prior, the law of the random effects and residuals, the intercept and the
response, and the off-diagonal median of a matrix. The statement that uses them is
`WantedExt.Biology.BayesianRKHSRegressionWanted.bayesianRKHSRegression`.

Source: P. Pérez and G. de los Campos, "Genome-Wide Regression and Prediction with the BGLR
Statistical Package", Genetics (2014), https://doi.org/10.1534/genetics.114.164442.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BayesianRKHSRegression

open Matrix MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open scoped Topology

/-- **Average squared marker distance.** For marker vectors `a` and `b`, the average
`(∑ k, (a k - b k) ^ 2) / p` of their squared coordinate differences. -/
noncomputable def markerDistance (p : ℕ) (a b : Fin p → ℝ) : ℝ :=
  (∑ k, (a k - b k) ^ 2) / p

/-- **Gaussian marker kernel.** The kernel `exp (-h * markerDistance p a b)` with bandwidth `h`,
normalized by the number of markers. -/
noncomputable def gaussianKernel (p : ℕ) (h : ℝ) (a b : Fin p → ℝ) : ℝ :=
  Real.exp (-h * markerDistance p a b)

/-- **Kernel matrix of a sample.** The matrix of the values `K (x i) (x j)` of the kernel `K` at the
individuals' marker vectors. -/
def kernelMatrix {n p : ℕ} (K : (Fin p → ℝ) → (Fin p → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => K (x i) (x j)

/-- **Scaled inverse-chi-square law.** With degrees of freedom `ν` and scale `s²`, the law of
`ν s² / Q`, where `Q ~ Gamma(ν/2, rate = 1/2) = chi-square(ν)`. -/
noncomputable def scaledInvChiSquare (ν s2 : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (1 / 2)).map (fun q => ν * s2 / q)

/-- **Parameters of Bayesian RKHS regression.** The triples `(μ, σ²_u, σ²_ε)`. -/
abbrev Parameters := ℝ × (ℝ × ℝ)

/-- **Random effects and residuals of Bayesian RKHS regression.** The pairs `(u, ε)`. -/
abbrev Effects (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- **Prior of Bayesian RKHS regression.** On `(μ, σ²_u, σ²_ε)`, Lebesgue (flat, improper) measure
on `μ` times the scaled inverse-chi-square laws with parameters `(νu, su2)` on `σ²_u` and
`(νε, sε2)` on `σ²_ε`. -/
noncomputable def parameterPrior (νu su2 νε sε2 : ℝ) : Measure Parameters :=
  (volume : Measure ℝ).prod
    ((scaledInvChiSquare νu su2).prod (scaledInvChiSquare νε sε2))

/-- **Law of the random effects and residuals.** Independent centered Gaussian effects with
covariance `σ²_u K` and `σ²_ε I`. -/
noncomputable def effectsLaw {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σu2 σε2 : ℝ) : Measure (Effects n) :=
  (multivariateGaussian 0 (σu2 • K)).prod
    (multivariateGaussian 0 (σε2 • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- **Intercept term of Bayesian RKHS regression.** The intercept-only mixed-model design `1 μ`. -/
noncomputable def intercept (n : ℕ) (μ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  toEuclideanLin (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ℝ))
    (WithLp.toLp 2 (fun (_ : Unit) => μ))

/-- **Response of Bayesian RKHS regression.** `y = 1 μ + I u + ε`, with identity random-effect
design. -/
noncomputable def response (n : ℕ) (z : Parameters × Effects n) :
    EuclideanSpace ℝ (Fin n) :=
  intercept n z.1.1 + toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) z.2.1 + z.2.2

/-- **Off-diagonal median of a matrix.** At least half the ordered off-diagonal entries lie on
either side. Nonemptiness excludes samples with fewer than two individuals. -/
noncomputable def offDiagonalMedian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ) : Prop := by
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)
  exact s.Nonempty ∧ s.card ≤ 2 * (s.filter (fun ij => A ij.1 ij.2 ≤ m)).card ∧
    s.card ≤ 2 * (s.filter (fun ij => m ≤ A ij.1 ij.2)).card

end Domains.Biology.StatisticalGenetics.BayesianRKHSRegression
