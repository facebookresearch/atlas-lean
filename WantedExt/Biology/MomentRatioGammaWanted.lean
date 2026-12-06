/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.RareVariantInference.BurdenSKAT
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace WantedExt.Biology.MomentRatioGammaWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The cumulant of order `k`, defined as the derivative at zero of the cumulant-generating
function. Its probabilistic interpretation requires an MGF finite near zero. -/
noncomputable def cumulant {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν : Measure Ω) (k : ℕ) : ℝ :=
  iteratedDeriv k (cgf X ν) 0

/-- Skewness from the third central moment and variance. The statistical interpretation
requires finite third moment and positive variance. -/
noncomputable def skewness {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν : Measure Ω) : ℝ :=
  centralMoment X 3 ν / (variance X ν) ^ (3 / 2 : ℝ)

/-- Kurtosis, including the Gaussian baseline of three, from the fourth central moment.
The statistical interpretation requires finite fourth moment and positive variance. -/
noncomputable def kurtosis {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν : Measure Ω) : ℝ :=
  centralMoment X 4 ν / (variance X ν) ^ 2

/-- **Moment-ratio gamma approximation of a noncentral Gaussian quadratic form.**
For `X ~ N(μ, Σ)`, `Σ` positive definite, and nonzero positive semidefinite `A`, the
quadratic form `Q = Xᵀ A X` has a noncentral weighted chi-square representation. Its
cumulants have the spectral and trace formulas below, and its variance, third and fourth
cumulants are positive. Its skewness is positive and its kurtosis exceeds three.

The unique positive gamma shape matching skewness divided by excess kurtosis is
`α = 9 γ² / (κ - 3)²`. Positive affine scaling then matches the mean and variance and
preserves standardized moments. The displayed gamma survival probability is the MR
approximation assigned to the right tail of `Q`; no exact equality with that tail or
universal approximation error bound is asserted. The minimized-error variant is
characterized by its unique positive stationary root and global minimum.

Finite moments and existence of an MGF near zero are conclusions for this Gaussian
model, not additional hypotheses. The central specialization reuses `weightedChiSq`;
its standard-Gaussian prerequisite is
`MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.stdGaussian_map_inner_eq_weightedChiSq`.

Source: Hong Zhang, Judong Shen and Zheyang Wu, "A Fast and Accurate Approximation to
the Distributions of Quadratic Forms of Gaussian Variables", Journal of Computational
and Graphical Statistics 31 (2022), 304–311, https://doi.org/10.1080/10618600.2021.2000423.
Numbering follows https://arxiv.org/abs/2005.00905v2, Section 2, Lemma 2.1 and the
moment-matching, moment-ratio and minimized-error methods. Simulation comparisons in
Section 3 are empirical context. -/
theorem_wanted moment_ratio_gamma {n : Type*} [Fintype n] [DecidableEq n]
    (μ : EuclideanSpace ℝ n) (V A : Matrix n n ℝ)
    (hV : V.PosDef) (hA : A.PosSemidef) (hA0 : A ≠ 0) :
    let ν := multivariateGaussian μ V
    let Q : EuclideanSpace ℝ n → ℝ := fun x => ofLp x ⬝ᵥ (A *ᵥ ofLp x)
    let c := cumulant Q ν
    let m := ∫ x, Q x ∂ν
    let v := variance Q ν
    let σ := Real.sqrt v
    let γ := skewness Q ν
    let κ := kurtosis Q ν
    let S := CFC.sqrt V
    let M := Sᵀ * A * S
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
      Integrable (fun x => Real.exp (t * Q x)) ν) ∧
    (∀ k : ℕ, Integrable (fun x => Q x ^ k) ν) ∧
    IsUnit S ∧
    (∃ (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (lam : n → ℝ),
      (∀ j, M *ᵥ ofLp (b j) = lam j • ofLp (b j)) ∧
      (∀ j, 0 ≤ lam j) ∧ lam ≠ 0 ∧
      (let δ : n → ℝ := fun j => ⟪b j, toLp 2 (S⁻¹ *ᵥ ofLp μ)⟫
       ν.map Q = (Measure.pi fun _ : n => gaussianReal 0 1).map
         (fun z => ∑ j, lam j * (z j + δ j) ^ 2) ∧
       (μ = 0 → ν.map Q =
         MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.weightedChiSq lam) ∧
       (∀ k : ℕ, 1 ≤ k →
         c k = 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
           ((∑ j, lam j ^ k) + (k : ℝ) * ∑ j, lam j ^ k * δ j ^ 2)) ∧
       (∀ k : ℕ, 1 ≤ k →
         c k = 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
           (trace ((A * V) ^ k) +
             (k : ℝ) * (ofLp μ ⬝ᵥ (((A * V) ^ (k - 1) * A) *ᵥ ofLp μ)))))) ∧
    m = c 1 ∧ v = c 2 ∧
    γ = c 3 / (c 2) ^ (3 / 2 : ℝ) ∧ κ = c 4 / (c 2) ^ 2 + 3 ∧
    0 < c 2 ∧ 0 < c 3 ∧ 0 < c 4 ∧ 0 < γ ∧ 3 < κ ∧
    (∀ α : ℝ, 0 < α →
      IsProbabilityMeasure (gammaMeasure α 1) ∧
      (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) (gammaMeasure α 1)) ∧
      (∫ y : ℝ, y ∂gammaMeasure α 1) = α ∧
      variance id (gammaMeasure α 1) = α ∧
      skewness id (gammaMeasure α 1) = 2 / Real.sqrt α ∧
      kurtosis id (gammaMeasure α 1) = 3 + 6 / α) ∧
    (∃ α a b : ℝ,
      0 < α ∧ 0 < a ∧
      skewness id (gammaMeasure α 1) / (kurtosis id (gammaMeasure α 1) - 3) =
        γ / (κ - 3) ∧
      α = 9 * γ ^ 2 / (κ - 3) ^ 2 ∧
      (∀ β : ℝ, 0 < β →
        skewness id (gammaMeasure β 1) / (kurtosis id (gammaMeasure β 1) - 3) =
          γ / (κ - 3) → β = α) ∧
      a = σ / Real.sqrt α ∧ b = m - a * α ∧
      (let T : ℝ → ℝ := fun y => a * y + b
       (∫ y, T y ∂gammaMeasure α 1) = m ∧
       variance T (gammaMeasure α 1) = v ∧
       skewness T (gammaMeasure α 1) = skewness id (gammaMeasure α 1) ∧
       kurtosis T (gammaMeasure α 1) = kurtosis id (gammaMeasure α 1) ∧
       (∀ q : ℝ, (gammaMeasure α 1).real {y | q < T y} =
         1 - cdf (gammaMeasure α 1) (Real.sqrt α / σ * (q - m) + α)))) ∧
    (let error : ℝ → ℝ := fun α =>
       (2 / Real.sqrt α - γ) ^ 2 + (3 + 6 / α - κ) ^ 2
     (∃! α : ℝ, 0 < α ∧
       γ * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0) ∧
     (∀ α : ℝ, 0 < α →
       ((∀ β : ℝ, 0 < β → error α ≤ error β) ↔
         γ * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0)))

end WantedExt.Biology.MomentRatioGammaWanted
