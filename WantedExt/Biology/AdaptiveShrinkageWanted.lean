/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.AdaptiveShrinkageWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The mixture proportions, including the null component, as a subset of a real vector space. -/
def simplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  Set.range (fun p : Convexity.StdSimplex ℝ (Fin (K + 1)) => (p.weights : Fin (K + 1) → ℝ))

/-- The prior g(·; σ, π) = ∑_{k=0}^{K} π_k N(0, σ_k²) on ℝ, a π-weighted mixture of centred normal
laws (weights read as max(π_k, 0)); a component with σ_k = 0 is the point mass at 0. -/
noncomputable def prior (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) : Measure ℝ :=
  ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2)

/-- The likelihood is obtained by integrating the conditional density against the joint prior. -/
noncomputable def likelihood (J K : ℕ) (σ : Fin (K + 1) → ℝ≥0) (s : Fin J → ℝ≥0)
    (x : Fin J → ℝ) (π : Fin (K + 1) → ℝ) : ℝ :=
  ∫ b : Fin J → ℝ, ∏ j, gaussianPDFReal (b j) (s j ^ 2) (x j)
    ∂Measure.pi (fun _ : Fin J => prior K σ π)

/-- Bayes' posterior, defined by reweighting the prior with the observation density. -/
noncomputable def posterior (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (∫⁻ b, gaussianPDF b (s ^ 2) x ∂prior K σ π)⁻¹ •
    (prior K σ π).withDensity (fun b => gaussianPDF b (s ^ 2) x)

/-- The posterior probabilities of the Gaussian components, including the null component. -/
noncomputable def posteriorWeights (K : ℕ) (σ : Fin (K + 1) → ℝ≥0)
    (π : Fin (K + 1) → ℝ) (s : ℝ≥0) (x : ℝ) : Fin (K + 1) → ℝ :=
  fun k => π k * gaussianPDFReal 0 (σ k ^ 2 + s ^ 2) x /
    ∑ l, π l * gaussianPDFReal 0 (σ l ^ 2 + s ^ 2) x

/-- **Adaptive shrinkage with a unimodal Gaussian-mixture prior.** Independent effects have a
common spike-and-normal-mixture prior on a fixed positive increasing scale grid, and their
estimates have conditionally independent normal sampling distributions with positive standard
errors. The estimates are independent with the displayed product mixture likelihood. Its
logarithm is the displayed sum of logarithms and is concave on the simplex, so maximizing it is
a convex optimization problem. Each posterior is an atom at zero plus normal components with
Bayes weights and the usual normal-normal posterior means and variances, including at fitted
weights. A null-favouring Dirichlet-type penalty multiplies the likelihood by `π₀ ^ c`, `c > 0`;
its maximizer has positive null weight and maximizes that weight among fits of equal likelihood.

The finite grid's being large and dense is a numerical design recommendation, not topological
density of a finite subset of the positive reals. Conditional laws are equal almost everywhere,
as is necessary for regular conditional distributions. The penalty family leaves its strength
unspecified, as in the page's practical refinement.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8). -/
public theorem_wanted adaptive_shrinkage_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J K : ℕ)
    (σ : Fin (K + 1) → ℝ≥0) (hσ₀ : σ 0 = 0) (hσ : StrictMono σ)
    (s : Fin J → ℝ≥0) (hs : ∀ j, 0 < s j)
    (π : Fin (K + 1) → ℝ) (hπ : π ∈ simplex K)
    (β βHat : Fin J → Ω → ℝ)
    (hβ : ∀ j, Measurable (β j)) (hβHat : ∀ j, Measurable (βHat j))
    (hpriorIndep : iIndepFun β μ)
    (hpriorLaw : ∀ j, μ.map (β j) = prior K σ π)
    (hlikelihood : condDistrib (fun ω j => βHat j ω) (fun ω j => β j ω) μ
      =ᵐ[μ.map (fun ω j => β j ω)]
        fun b => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2))) :
    prior K σ π = ENNReal.ofReal (π 0) • Measure.dirac 0 +
      ∑ k : Fin K, ENNReal.ofReal (π k.succ) • gaussianReal 0 (σ k.succ ^ 2) ∧
    iIndepFun βHat μ ∧
    (∀ j, μ.map (βHat j) =
      ∑ k, ENNReal.ofReal (π k) • gaussianReal 0 (σ k ^ 2 + s j ^ 2)) ∧
    (∀ ρ ∈ simplex K, ∀ x : Fin J → ℝ,
      likelihood J K σ s x ρ =
        ∏ j, ∑ k, ρ k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j)) ∧
    μ.map (fun ω j => βHat j ω) =
      volume.withDensity (fun x => ENNReal.ofReal (likelihood J K σ s x π)) ∧
    (∀ x : Fin J → ℝ,
      (∀ ρ ∈ simplex K, 0 < likelihood J K σ s x ρ ∧
        Real.log (likelihood J K σ s x ρ) =
          ∑ j, Real.log (∑ k, ρ k * gaussianPDFReal 0 (σ k ^ 2 + s j ^ 2) (x j))) ∧
      ConcaveOn ℝ (simplex K) (fun ρ => Real.log (likelihood J K σ s x ρ)) ∧
      ConvexOn ℝ (simplex K) (fun ρ => -Real.log (likelihood J K σ s x ρ)) ∧
      (∃ πHat ∈ simplex K,
        (∀ ρ ∈ simplex K, likelihood J K σ s x ρ ≤ likelihood J K σ s x πHat) ∧
        (∀ ρ ∈ simplex K,
          -Real.log (likelihood J K σ s x πHat) ≤ -Real.log (likelihood J K σ s x ρ))) ∧
      (∀ c : ℝ, 0 < c → ∃ πHat ∈ simplex K, 0 < πHat 0 ∧
        (∀ ρ ∈ simplex K,
          likelihood J K σ s x ρ * (ρ 0) ^ c ≤
            likelihood J K σ s x πHat * (πHat 0) ^ c) ∧
        (∀ ρ ∈ simplex K, likelihood J K σ s x ρ = likelihood J K σ s x πHat →
          ρ 0 ≤ πHat 0))) ∧
    (∀ ρ ∈ simplex K, ∀ j : Fin J, ∀ x : ℝ,
      posteriorWeights K σ ρ (s j) x ∈ simplex K ∧
      posterior K σ ρ (s j) x =
        ENNReal.ofReal (posteriorWeights K σ ρ (s j) x 0) • Measure.dirac 0 +
          ∑ k : Fin K, ENNReal.ofReal (posteriorWeights K σ ρ (s j) x k.succ) •
            gaussianReal
              ((σ k.succ ^ 2 : ℝ≥0) / (σ k.succ ^ 2 + s j ^ 2) * x)
              (σ k.succ ^ 2 * s j ^ 2 / (σ k.succ ^ 2 + s j ^ 2))) ∧
    (∀ j, condDistrib (β j) (βHat j) μ =ᵐ[μ.map (βHat j)]
      fun x => posterior K σ π (s j) x)

end WantedExt.Biology.AdaptiveShrinkageWanted
