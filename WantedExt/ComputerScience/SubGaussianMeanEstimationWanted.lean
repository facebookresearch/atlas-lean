/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.CovarianceMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sub-Gaussian mean estimation criterion (wanted statement)

A mean estimator is sub-Gaussian over a class of finite-second-moment distributions when its
Euclidean error at confidence `1 - δ` is controlled by the additive benchmark
`√(Tr Σ / n) + √(‖Σ‖op log(1/δ) / n)`, after Lugosi–Mendelson.
-/

namespace Cslib.MachineLearning.MeanEstimation

open Matrix MeasureTheory
open scoped ENNReal

/-- The class `𝒫₂(ℝᵈ)`: Borel probability measures on `ℝᵈ` (as
`EuclideanSpace ℝ (Fin d)`, whose canonical measurable structure is the Borel one) with finite
second moment `E[‖X‖₂²] < ∞`, stated as a lower Lebesgue integral. -/
public noncomputable def secondMomentClass (d : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  { P | IsProbabilityMeasure P ∧ ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ^ 2 ∂P < ⊤ }

/-- **Mean vector.** For a measure $P$ on $\mathbb{R}^d$, the Bochner integral
$\mu(P) = \int x \, dP(x)$: the mean $\mathbb{E}_P[X]$ when $P$ is a probability measure with
finite first moment, and $0$ when the identity is not $P$-integrable. -/
public noncomputable def meanVector (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂P

/-- Covariance matrix `Σ(P)` of a Borel probability measure on `ℝᵈ`, via the covariance matrix
of the coordinate projections: entry `(i, j)` is `cov[X i, X j; P]`. -/
public noncomputable def covarianceMatrix (d : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  MathlibExt.Probability.Finance.PortfolioVariance.covMatrix P fun i x => x i

/-- **Supremum of the quadratic form on the unit sphere.** For a square real matrix `A`,
`sup_{‖u‖₂ = 1} uᵀAu`, taken with `sSup` over the Euclidean unit sphere. -/
public noncomputable def spectralNorm (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin d) => u ⬝ᵥ (A *ᵥ u)) '' { u | ‖u‖ = 1 })

/-- **Sub-Gaussian mean estimator.** Given `d ≥ 1` and `n ≥ 1`, a measurable estimator
`μ̂ₙ : (ℝᵈ)ⁿ → ℝᵈ` is sub-Gaussian with constant `C > 0` over a class `𝒫 ⊆ 𝒫₂(ℝᵈ)` at
confidence level `δ ∈ (0, 1)` when, for every `P ∈ 𝒫` and i.i.d. sample `X₁, …, Xₙ ∼ P`,
the error exceeds `C(√(Tr Σ(P)/n) + √(‖Σ(P)‖op log(1/δ)/n))` with probability at most `δ`.
The estimator may depend on `δ`: both are parameters of the predicate. The i.i.d. law is the
product measure, and `d ≥ 1` keeps the unit sphere in `spectralNorm` nonempty.

Sources: G. Lugosi and S. Mendelson, _Mean estimation and regression under heavy-tailed
distributions: a survey_, Foundations of Computational Mathematics 19(5) (2019), 1145–1190,
Section 3, Equation (3.1), `https://doi.org/10.1007/s10208-019-09427-x`; G. Lugosi and
S. Mendelson, _Sub-Gaussian estimators of the mean of a random vector_, The Annals of
Statistics 47(2) (2019), 783–794, Section 1, `https://doi.org/10.1214/17-AOS1639`. -/
public def_wanted isSubGaussian (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    { IsSubGaussian : Set (Measure (EuclideanSpace ℝ (Fin d))) → ℝ → ℝ →
        ((Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) → Prop //
      ∀ (Pcal : Set (Measure (EuclideanSpace ℝ (Fin d)))) (δ C : ℝ)
        (muHat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
        IsSubGaussian Pcal δ C muHat ↔
          (0 < δ ∧ δ < 1 ∧ 0 < C ∧ Measurable muHat ∧ Pcal ⊆ secondMomentClass d ∧
            ∀ P ∈ Pcal, (Measure.pi fun _ : Fin n => P)
              { S | C * (Real.sqrt (Matrix.trace (covarianceMatrix d P) / (n : ℝ)) +
                Real.sqrt (spectralNorm d (covarianceMatrix d P) * Real.log (1 / δ) /
                  (n : ℝ))) < ‖muHat S - meanVector d P‖ } ≤ ENNReal.ofReal δ) }

end Cslib.MachineLearning.MeanEstimation
