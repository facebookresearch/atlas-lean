/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.CochranIndependence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Between- and within-individual decomposition of multi-context expression -/

@[expose] public section

namespace WantedExt.Biology.MultiContextExpressionWanted

open MeasureTheory ProbabilityTheory

/-- The context mean for each individual, grouping the complete observation array by individual. -/
noncomputable def shared {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) : I → ℝ :=
  groupMean Prod.fst E

/-- Expression remaining after subtracting the individual's context mean. -/
noncomputable def specific {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    (E : I × C → ℝ) (p : I × C) : ℝ :=
  E p - shared E p.1

/-- Coordinatewise context mean of the context-specific genetic effect vectors. -/
noncomputable def meanEffect {C K : Type*} [Fintype C] (γ : C → K → ℝ) : K → ℝ :=
  fun k => groupMean (fun _ : C => ()) (fun c => γ c k) ()

/-- Expression of individual `i` in context `c` under the shared-effect, context-effect and noise
model, `g_i ⬝ β + g_i ⬝ γ_c + ε_ic`, for one gene and one realization: the shared and
context-specific effect vectors enter through dot products with the genotype vector `g_i`, and the
noise is added. -/
def geneticExpression {I C K : Type*} [Fintype K] (g : I → K → ℝ)
    (β : K → ℝ) (γ : C → K → ℝ) (ε : I × C → ℝ) (p : I × C) : ℝ :=
  dotProduct (g p.1) β + dotProduct (g p.1) (γ p.2) + ε p

/-- Fix a gene measured on a complete finite nonempty individual-by-context array. Each
context is centered and scaled over individuals. Then the expression has zero grand mean, and
the context mean and its residual decompose expression, have zero individual residual sums, are
orthogonal as arrays, and split the total sum of squares into between- and within-individual
contributions.

For the generative model `geneticExpression`, with each individual's noise vector independent
of their genotype vector, the shared genetic effect is `β + meanEffect γ`, and the specific
effect is `γ c - meanEffect γ`; the noise is respectively its context mean and its residual.
Shifting `β` by any vector and every `γ c` by its negative preserves the model and these
deviations, so the context-specific label identifies deviations rather than an absolute
allocation between shared and context effects. This does not assert statistical identification
of effect coordinates without assumptions on the genotype design.

For exchangeable within-individual noise with common positive finite variance `σ2` and
off-diagonal Pearson correlation `ρ` (the covariance of two distinct contexts divided by the
product of their standard deviations), the off-diagonal covariance is `σ2 * ρ` and the specific
noise variance is
`σ2 * (1 - ρ) * (1 - 1 / C)`, a nonincreasing function of `ρ`. Square integrability and a
probability measure make variance finite; positive variance is the domain condition for Pearson
correlation. A single context is allowed and gives zero residual variance. Sample normalization
is imposed on the observed array, while the model identities hold for every realization.

Source: M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation
resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods, "An overview of
the CONTENT model", Equations (1)–(3), "Decomposing multilevel data", Equations (4)–(5), and "A
formal description of CONTENT", https://doi.org/10.1038/s41467-022-33212-0. The source does not
print the zero individual residual sums, the sum-of-squares split, the model identities, the
shift statement or the specific-noise variance. -/
public theorem_wanted between_within_decomposition
    {I C : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype C] [Nonempty C] (E : I × C → ℝ)
    (hcenter : ∀ c, (∑ i, E (i, c)) / (Fintype.card I : ℝ) = 0)
    (hscale : ∀ c, (∑ i, E (i, c) ^ 2) / (Fintype.card I : ℝ) = 1) :
    (∀ i, shared E i = (∑ c, E (i, c)) / (Fintype.card C : ℝ)) ∧
    (∀ p, E p = shared E p.1 + specific E p) ∧
    (∑ p, E p) / ((Fintype.card I : ℝ) * (Fintype.card C : ℝ)) = 0 ∧
    (∀ i, ∑ c, specific E (i, c) = 0) ∧
    dotProduct (fun p : I × C => shared E p.1) (specific E) = 0 ∧
    (∑ p, E p ^ 2) =
      (Fintype.card C : ℝ) * (∑ i, shared E i ^ 2) + (∑ p, specific E p ^ 2) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (K : Type*) [Fintype K] (g : Ω → I → K → ℝ) (β : K → ℝ)
      (γ : C → K → ℝ) (ε : Ω → I × C → ℝ)
      (hgenotype : ∀ i, AEMeasurable (fun ω => g ω i) μ)
      (hnoise : ∀ i, AEMeasurable (fun ω c => ε ω (i, c)) μ)
      (hindep : ∀ i, IndepFun (fun ω c => ε ω (i, c)) (fun ω => g ω i) μ),
      (∀ k, meanEffect γ k = (∑ c, γ c k) / (Fintype.card C : ℝ)) ∧
      (∀ ω i, shared (geneticExpression (g ω) β γ (ε ω)) i =
        dotProduct (g ω i) (β + meanEffect γ) + shared (ε ω) i) ∧
      (∀ ω i c, specific (geneticExpression (g ω) β γ (ε ω)) (i, c) =
        dotProduct (g ω i) (γ c - meanEffect γ) + specific (ε ω) (i, c)) ∧
      (∀ δ : K → ℝ,
        (∀ ω, geneticExpression (g ω) (β + δ) (fun c => γ c - δ) (ε ω) =
          geneticExpression (g ω) β γ (ε ω)) ∧
        (∀ c, (γ c - δ) - meanEffect (fun c => γ c - δ) = γ c - meanEffect γ)) ∧
      (∀ (σ2 ρ : ℝ) (hvariance_pos : 0 < σ2)
        (hL2 : ∀ i c, MemLp (fun ω => ε ω (i, c)) 2 μ)
        (hexchangeable : ∀ i (π : Equiv.Perm C),
          IdentDistrib (fun ω c => ε ω (i, c)) (fun ω c => ε ω (i, π c)) μ μ)
        (hvariance : ∀ i c, variance (fun ω => ε ω (i, c)) μ = σ2)
        (hcorrelation : ∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ /
            (Real.sqrt (variance (fun ω => ε ω (i, c)) μ) *
              Real.sqrt (variance (fun ω => ε ω (i, c')) μ)) = ρ),
        (∀ i c c', c ≠ c' →
          covariance (fun ω => ε ω (i, c)) (fun ω => ε ω (i, c')) μ = σ2 * ρ) ∧
        (∀ i c, variance (fun ω => specific (ε ω) (i, c)) μ =
          σ2 * (1 - ρ) * (1 - 1 / (Fintype.card C : ℝ))) ∧
        Antitone (fun r : ℝ => σ2 * (1 - r) * (1 - 1 / (Fintype.card C : ℝ)))))

end WantedExt.Biology.MultiContextExpressionWanted
