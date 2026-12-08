/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.RegionalHeterogeneity
public import MathlibExt.Probability.Statistics.MultipleTesting.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace WantedExt.Biology.BinomialGLMInteractionWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.RegionalHeterogeneity
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped BigOperators

/-- Success probability of gene `i` in sample `j`: the inverse logit of the gene effect `α i` plus
the sample-wide cellularity shift `β j` plus the departure `γ i j`. -/
noncomputable def successProbability {g b : ℕ} (α : Fin g → ℝ) (β : Fin b → ℝ)
    (γ : Fin g → Fin b → ℝ) (i : Fin g) (j : Fin b) : ℝ :=
  Real.sigmoid (α i + β j + γ i j)

/-- Sum-to-zero constraints: the sample effects `β j` sum to zero, and the interactions `γ i j` sum
to zero over samples for each gene and over genes for each sample. -/
def CenteredEffects {g b : ℕ} (β : Fin b → ℝ) (γ : Fin g → Fin b → ℝ) : Prop :=
  (∑ j, β j) = 0 ∧ (∀ i, (∑ j, γ i j) = 0) ∧ (∀ j, (∑ i, γ i j) = 0)

/-- Quasi-binomial moments for real-valued latent quasi-counts with finite second moments.
No support bound is imposed on these variables; the observed reads retain `Panel`'s bounds. -/
def OverdispersedBinomial {g b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Panel g b) (X : Fin g → Fin b → Ω → ℝ)
    (α : Fin g → ℝ) (β : Fin b → ℝ) (γ : Fin g → Fin b → ℝ) (φ : ℝ) : Prop :=
  1 ≤ φ ∧ ∀ i j,
    Measurable (X i j) ∧ MemLp (X i j) 2 P ∧
    (∫ ω, X i j ω ∂P) = (s.read i j).depth * successProbability α β γ i j ∧
    variance (X i j) P =
      φ * (s.read i j).depth * successProbability α β γ i j *
        (1 - successProbability α β γ i j)

/-- Additive logit predictors; their quotient in the full predictor space is the interaction
space, so its dimension counts identifiable interactions independently of coordinates. -/
def mainEffectSpace (g b : ℕ) : Submodule ℝ (Fin g → Fin b → ℝ) where
  carrier := {η | ∃ α : Fin g → ℝ, ∃ β : Fin b → ℝ, ∀ i j, η i j = α i + β j}
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  add_mem' := by
    rintro η ζ ⟨α, β, hη⟩ ⟨α', β', hζ⟩
    exact ⟨α + α', β + β', fun i j => by simp [hη i j, hζ i j]; ring⟩
  smul_mem' := by
    rintro c η ⟨α, β, hη⟩
    exact ⟨c • α, c • β, fun i j => by simp [hη i j, mul_add]⟩

/-- The tumour-wide interaction null: every interaction vanishes, `γ i j = 0` for all genes `i` and
samples `j`. -/
def InteractionNull {g b : ℕ} (γ : Fin g → Fin b → ℝ) : Prop :=
  ∀ i j, γ i j = 0

/-- The gene-specific null: all interactions of the selected gene `k` vanish, `γ k j = 0` for every
sample `j`. -/
def GeneInteractionNull {g b : ℕ} (γ : Fin g → Fin b → ℝ) (k : Fin g) : Prop :=
  ∀ j, γ k j = 0

/-- The alternative for a gene-specific test adds sample interactions on that gene alone. -/
def geneOnlySpace (g b : ℕ) (k : Fin g) : Set (Fin g → Fin b → ℝ) :=
  {η | ∃ α : Fin g → ℝ, ∃ β δ : Fin b → ℝ,
    ∀ i j, η i j = α i + β j + if i = k then δ j else 0}

/-- Gene-specific reference degrees of freedom are the increase in identifiable model dimension. -/
noncomputable def geneDegreesOfFreedom (g b : ℕ) (k : Fin g) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (geneOnlySpace g b k)) -
    Module.finrank ℝ (mainEffectSpace g b)

/-- Binomial log likelihood up to the parameter-independent combinatorial constant. -/
noncomputable def binomialLogLik {g b : ℕ} (s : Panel g b)
    (η : Fin g → Fin b → ℝ) : ℝ :=
  ∑ i, ∑ j, ((s.read i j).variant * Real.log (Real.sigmoid (η i j)) +
    ((s.read i j).depth - (s.read i j).variant : ℕ) *
      Real.log (1 - Real.sigmoid (η i j)))

/-- A likelihood supremum allows boundary fits without assuming a finite logistic maximizer. -/
noncomputable def fittedLogLik {g b : ℕ} (s : Panel g b)
    (S : Set (Fin g → Fin b → ℝ)) : ℝ :=
  sSup (binomialLogLik s '' S)

/-- Twice the fitted log-likelihood improvement over the additive null, divided by dispersion. -/
noncomputable def scaledDeviance {g b : ℕ} (s : Panel g b) (φ : ℝ)
    (S : Set (Fin g → Fin b → ℝ)) : ℝ :=
  2 * (fittedLogLik s S - fittedLogLik s (mainEffectSpace g b)) / φ

/-- Chi-square reference tail: gamma shape `d / 2` and rate `1 / 2`, for positive `d`. -/
noncomputable def referencePValue (d : ℕ) (D : ℝ) : ℝ :=
  (gammaMeasure ((d : ℝ) / 2) (1 / 2)).real (Set.Ioi D)

/-- Significance levels in `[0, 1]` at which the BH step-up rule rejects a tumour. -/
def bhRejectionLevels {m : ℕ} (p : Fin m → ℝ) (t : Fin m) : Set ℝ :=
  {q : ℝ | q ∈ Set.Icc 0 1 ∧
    p t ≤ q * stepUpIndex (fun k => q * k / m) p / m}

/-- BH adjusted p-value: the infimum of the significance levels in `[0, 1]` at which the BH step-up
rule rejects (`bhRejectionLevels`). -/
noncomputable def bhAdjustedPValue {m : ℕ} (p : Fin m → ℝ) (t : Fin m) : ℝ :=
  sInf (bhRejectionLevels p t)

/-- An observed tumour's interaction tests and its p-value after correction across tumours. -/
structure TestResult (g : ℕ) where
  statistic : ℝ
  geneStatistic : Fin g → ℝ
  genePValue : Fin g → ℝ
  pValue : ℝ
  adjustedPValue : ℝ
  nullHypothesis : Prop
  geneNullHypothesis : Fin g → Prop
  geneRejectsNull : Fin g → Prop
  rejectsNull : Prop
  heterogeneous : Prop

/-- **Binomial GLM interaction test for intratumour heterogeneity.** On the read counts used by
`Panel.heterogeneityIndex`, use the quasi-binomial model with inverse-logit gene effects `α`,
sample-wide cellularity shifts `β`, and interactions `γ`, with mean `n * π` and variance
`φ * n * π * (1 - π)`. The dispersion `φ ≥ 1` is fixed across fits. The sample effects and
interactions satisfy the sum-to-zero constraints `CenteredEffects`. Each tumour `t` has its own gene
and sample counts `g t` and `b t`: there are `g t * b t` observations, `g t + b t - 1` main-effect
parameters, and at most `(g t - 1) * (b t - 1)` identifiable interactions.

Compare the additive null `∀ i j, γ t i j = 0` to the full model using twice the improvement in
binomial log likelihood divided by `φ`, with a chi-square reference having
`(g t - 1) * (b t - 1)` degrees of freedom. The gene-specific comparison adds interactions on
that gene only and has null `∀ j, γ t k j = 0`; its chi-square reference degrees of freedom are
the increase in model dimension. Correct tumour p-values with the Benjamini–Hochberg step-up
procedure over the entire family and call a tumour heterogeneous at the supplied corrected
significance level. Raw p-values lie in `[0, 1]`, and each BH adjustment set is nonempty.

This is a specification of the testing procedure, not an exact finite-sample chi-square-law or
FDR-control claim. The latent `X` are real-valued quasi-counts with finite second moments, not
bounded binomial random counts: only their quasi-binomial moments are specified. In particular,
there is no restriction `φ ≤ n` on a cell's depth. The observed realization remains the bounded
integer reads in `Panel`. At least two genes per tumour are required for positive reference
degrees of freedom; `Panel` already requires at least two samples, positive depths, and sample
signal. Likelihood suprema include boundary fits.

Source: L. R. Yates et al., "Subclonal diversification of primary breast cancer revealed by
multiregion sequencing", Nature Medicine 21 (2015), 751–759, Online Methods, "Measuring
heterogeneity in targeted capture data", part (iv), "Testing for heterogeneity",
https://doi.org/10.1038/nm.3886. -/
def_wanted binomialGLMInteractionTest {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ω₀ : Ω) (m : ℕ)
    (g b : Fin m → ℕ) (hg : ∀ t, 2 ≤ g t) (hm : 0 < m)
    (s : (t : Fin m) → Panel (g t) (b t))
    (X : (t : Fin m) → Fin (g t) → Fin (b t) → Ω → ℝ)
    (α : (t : Fin m) → Fin (g t) → ℝ) (β : (t : Fin m) → Fin (b t) → ℝ)
    (γ : (t : Fin m) → Fin (g t) → Fin (b t) → ℝ) (φ q : ℝ)
    (hq : q ∈ Set.Ioo 0 1)
    (hmodel : ∀ t, OverdispersedBinomial P (s t) (X t) (α t) (β t) (γ t) φ)
    (hcentered : ∀ t, CenteredEffects (β t) (γ t))
    (hread : ∀ t i j, X t i j ω₀ = (((s t).read i j).variant : ℝ)) :
    {result : (t : Fin m) → TestResult (g t) // ∀ t,
      Fintype.card (Fin (g t) × Fin (b t)) = g t * b t ∧
      Module.finrank ℝ (mainEffectSpace (g t) (b t)) = g t + b t - 1 ∧
      Module.finrank ℝ ((Fin (g t) → Fin (b t) → ℝ) ⧸ mainEffectSpace (g t) (b t)) =
        (g t - 1) * (b t - 1) ∧
      (∀ r : ℕ, ∀ v : Fin r →
          ((Fin (g t) → Fin (b t) → ℝ) ⧸ mainEffectSpace (g t) (b t)),
        LinearIndependent ℝ v → r ≤ (g t - 1) * (b t - 1)) ∧
      ((result t).nullHypothesis ↔ InteractionNull (γ t)) ∧
      (∀ k, (result t).geneNullHypothesis k ↔ GeneInteractionNull (γ t) k) ∧
      (result t).statistic = scaledDeviance (s t) φ Set.univ ∧
      0 ≤ (result t).statistic ∧
      (∀ k, (result t).geneStatistic k =
          scaledDeviance (s t) φ (geneOnlySpace (g t) (b t) k) ∧
        0 ≤ (result t).geneStatistic k ∧
        0 < geneDegreesOfFreedom (g t) (b t) k ∧
        (result t).genePValue k =
          referencePValue (geneDegreesOfFreedom (g t) (b t) k) ((result t).geneStatistic k) ∧
        (result t).genePValue k ∈ Set.Icc 0 1 ∧
        ((result t).geneRejectsNull k ↔ (result t).genePValue k ≤ q)) ∧
      (result t).pValue =
        referencePValue ((g t - 1) * (b t - 1)) (result t).statistic ∧
      (result t).pValue ∈ Set.Icc 0 1 ∧
      ((result t).rejectsNull ↔ (result t).pValue ≤ q) ∧
      (bhRejectionLevels (fun u => (result u).pValue) t).Nonempty ∧
      (result t).adjustedPValue = bhAdjustedPValue (fun u => (result u).pValue) t ∧
      ((result t).heterogeneous ↔
        (result t).pValue ≤ q *
          stepUpIndex (fun k => q * k / m) (fun u => (result u).pValue) / m)}

end WantedExt.Biology.BinomialGLMInteractionWanted
