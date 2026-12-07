/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.InformationTheory.LogLoss
public import Domains.Biology.Immunology.HeteroscedasticAffinity
public import Mathlib.Data.EReal.Basic

/-! # Joint heteroscedastic affinity and ligand-presentation training -/

@[expose] public section

namespace WantedExt.Biology.HeteroscedasticAffinityWanted

open Real ProbabilityTheory MeasureTheory
open Domains.Biology.Immunology.HeteroscedasticAffinity
open Cslib.MachineLearning.InformationTheory
open scoped BigOperators ENNReal NNReal

/-- Binary presentation cross-entropy in natural-log units. The prerequisite's average on a
singleton is its per-example loss in bits; multiplication by `log 2` converts to nats. -/
noncomputable def presentationTerm {X : Type*} (f : X → PMF Bool) (x : X) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (log 2) * crossEntropyLoss f (fun _ : Fin 1 => (x, b))

/-- Joint affinity and presentation loss, summing only observed labels. Extended reals allow
negative Gaussian log-density terms and infinite cross-entropy for impossible labels. -/
noncomputable def jointAffinityPresentationLoss {Θ X ι : Type*} [Fintype ι]
    (mean : Θ → X → ℝ) (var : Θ → X → ℝ≥0) (presentation : Θ → X → PMF Bool)
    (x : ι → X) (a : ι → Option AffinityLabel) (y : ι → Option Bool) (θ : Θ) : EReal :=
  (affinityLoss mean var x a θ : EReal) +
    (∑ i, (y i).elim 0 (presentationTerm (presentation θ) (x i))).toEReal

/-- **Heteroscedastic Gaussian likelihood and joint training.** For peptide–MHC inputs `X`,
`mean` and strictly positive `var` specify the Gaussian law of measured affinity, equivalently
true affinity plus zero-mean Gaussian noise. On a finite measured sample `(x i, b i)`, assume
conditional independence through the likelihood factorization `hlikelihood`. The negative
log-likelihood is half the sum of precision-weighted squared residuals and log-variances,
plus the parameter-independent constant `card ι * log (2π) / 2`; its minimizers are exactly
likelihood maximizers. The reciprocal variance weights residuals, while the increasing
log-variance term penalizes variance inflation.

An upper or lower affinity bound contributes the full Gaussian term at its threshold only
when the predicted mean violates it; a satisfied bound, including equality, contributes zero.
The joint objective adds binary presentation cross-entropy, with each label type summed only
where observed. Here `p_θ(x) = (presentation θ x true).toReal`; a `PMF Bool` also supplies the
complementary probability. Cross-entropy is converted from bits to nats and retains infinity
at impossible observed labels. For the exact-data specialization take
`a i = some (.exact (b i))`; arbitrary finite observed subsets can be used as the index type.
Constants for active bounds remain inside their terms because their activation depends on `θ`.

Source: H. Zeng and D. K. Gifford, "DeepLigand: accurate prediction of MHC class I ligands
using peptide embedding", Bioinformatics 35 (2019), i278–i283, Section 2.2,
https://doi.org/10.1093/bioinformatics/btz330. -/
public theorem_wanted heteroscedasticGaussianLikelihood_jointLoss
    {Θ X ι : Type*} [Fintype ι]
    (mean : Θ → X → ℝ) (var : Θ → X → ℝ≥0) (presentation : Θ → X → PMF Bool)
    (law : Θ → X → Measure ℝ) (x : ι → X) (b : ι → ℝ)
    (a : ι → Option AffinityLabel) (y : ι → Option Bool) (likelihood : Θ → ℝ)
    (hvar : ∀ θ z, 0 < var θ z)
    (hgaussian : ∀ θ z, law θ z = gaussianReal (mean θ z) (var θ z))
    (hlikelihood : ∀ θ, likelihood θ =
      ∏ i, gaussianPDFReal (mean θ (x i)) (var θ (x i)) (b i)) :
    (∀ θ z, law θ z = volume.withDensity (gaussianPDF (mean θ z) (var θ z))) ∧
    (∀ θ, affinityLoss mean var x (fun i => some (.exact (b i))) θ =
      (∑ i, ((b i - mean θ (x i)) ^ 2 / var θ (x i) + log (var θ (x i)))) / 2 +
        Fintype.card ι * log (2 * π) / 2) ∧
    (∀ θ, affinityLoss mean var x (fun i => some (.exact (b i))) θ =
      -log (likelihood θ)) ∧
    (∀ (S : Set Θ) (θ₀ : Θ), θ₀ ∈ S →
      (IsMaxOn likelihood S θ₀ ↔
        IsMinOn (affinityLoss mean var x (fun i => some (.exact (b i)))) S θ₀)) ∧
    (∀ θ z c,
      affinityTerm (mean θ z) (var θ z) (.atMost c) =
        (if c < mean θ z then affinityTerm (mean θ z) (var θ z) (.exact c) else 0) ∧
      affinityTerm (mean θ z) (var θ z) (.atLeast c) =
        (if mean θ z < c then affinityTerm (mean θ z) (var θ z) (.exact c) else 0)) ∧
    (∀ θ, jointAffinityPresentationLoss mean var presentation x a y θ =
      ((∑ i, (a i).elim 0 (affinityTerm (mean θ (x i)) (var θ (x i))) : ℝ) : EReal) +
        (∑ i, (y i).elim 0 (presentationTerm (presentation θ) (x i))).toEReal) ∧
    (∀ θ z label, presentationTerm (presentation θ) z label =
      if presentation θ z label = 0 then ∞
      else ENNReal.ofReal (-log (presentation θ z label).toReal))

end WantedExt.Biology.HeteroscedasticAffinityWanted
