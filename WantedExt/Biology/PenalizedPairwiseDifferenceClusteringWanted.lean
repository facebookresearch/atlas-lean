/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Penalized pairwise-difference clustering of cellular prevalence -/

@[expose] public section

namespace WantedExt.Biology.PenalizedPairwiseDifferenceClusteringWanted

open Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
  MathlibExt.Biology.CancerGenomics.DetectionPower

/-- The logistic prevalence in the page's exponential-ratio notation. -/
theorem sigmoid_eq_exp_ratio (ω : ℝ) :
    Real.sigmoid ω = Real.exp ω / (1 + Real.exp ω) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- The initial cluster containing variant `i`, defined by equality of fitted logits. -/
noncomputable def fittedCluster {N : ℕ} (ω : Fin N → ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => ω j = ω i

/-- Log likelihood of the independent-binomial working model. For `IsClipFit`, all expected
variant allele fractions are interior and every likelihood factor is positive. -/
noncomputable def binomialLogLikelihood {N : ℕ} (ρ : ℝ) (v : Fin N → Variant)
    (ω : Fin N → ℝ) : ℝ :=
  ∑ i, Real.log (binomPmf (v i).depth (expectedVAF ρ (v i) (ω i)) (v i).reads)

/-- Simultaneous merging into surviving initial clusters. Clusters with at least 1% of
variants retain their fitted prevalence. Smaller clusters move as a whole to a nearest
surviving cluster, using absolute differences of fitted cellular prevalences; ties are allowed. -/
def IsSmallClusterMerge {N : ℕ} (ω : Fin N → ℝ) (merge : Fin N → Fin N) : Prop :=
  (∀ i j, ω i = ω j → ω (merge i) = ω (merge j)) ∧
  (∀ i, N ≤ 100 * (fittedCluster ω i).card → ω (merge i) = ω i) ∧
  (∀ i, 100 * (fittedCluster ω i).card < N →
    N ≤ 100 * (fittedCluster ω (merge i)).card ∧
    ∀ j, N ≤ 100 * (fittedCluster ω j).card →
      |Real.sigmoid (ω i) - Real.sigmoid (ω (merge i))| ≤
        |Real.sigmoid (ω i) - Real.sigmoid (ω j)|)

/-- CliP estimates as the set of admissible tuning-parameter, fitted-logit, and final-partition
triples. For each candidate `lam ∈ Λ`, fitting minimizes half the sum of
`nᵢ(θᵢ-rᵢ/nᵢ)^2/(θᵢ(1-θᵢ))` plus `∑ᵢ<ⱼ pen lam |ωᵢ-ωⱼ|`. The existing multiplicity is
`max 1 (round ((rᵢ/nᵢ)(ρ Cᵢ + 2(1-ρ))/ρ))`, and
`θᵢ = sigmoid(ωᵢ) mᵢ / (ρ Cᵢ + 2(1-ρ))`. The working read model is independent binomial,
with log likelihood `binomialLogLikelihood`. The penalty family is supplied, nonnegative on
nonnegative arguments and zero at zero; lasso, MCP and SCAD are instances. Zero at zero makes
the diagonal terms in `clipObjective` vanish.

The supplied `select lam ω` chooses among fits on the finite regularization grid. An
information-criterion instance minimizes `κ k(ω) - 2 ℓ(ω)` over all such fits, with
`ℓ = binomialLogLikelihood ρ v`: AIC takes `κ = 2`, BIC takes `κ = log s` for a supplied
sample size `s > 1`, and the parameter-count convention `k` is supplied by the instance.
A bootstrap likelihood-ratio instance uses statistics `2(ℓ(ω_alt) - ℓ(ω_null))` and
bootstrap-calibrated critical values; the reference fits and rule choosing among accepted
fits belong to that instance. Selection need not minimize a scalar criterion.

Equal fitted logits form initial clusters. The final partition merges clusters holding
strictly fewer than 1% of variants into a nearest surviving larger cluster. Explicit
conventions are half-integer rounding upwards, simultaneous merging into initial clusters
of size at least 1%, and absolute cellular-prevalence distance. Ties are retained. Interior
variant allele fractions are required by `IsClipFit` for its variance denominator to be
positive. No existence or uniqueness of a fit or surviving cluster is asserted: the set
may be empty.

Source: S. C. Dentro, I. Leshchiner, K. Haase et al., "Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes", Cell 184 (2021), STAR Methods, "CliP
(Clonal structure identification through Penalizing on pairwise difference)",
https://doi.org/10.1016/j.cell.2021.03.009. -/
public def_wanted clipEstimates (N : ℕ) (ρ : ℝ) (v : Fin N → Variant) (Λ : Finset ℝ)
    (pen : ℝ → ℝ → ℝ) (select : ℝ → (Fin N → ℝ) → Prop)
    (hN : 0 < N) (hρ : ρ ∈ Set.Ioc 0 1) (hΛ : Λ.Nonempty)
    (hLam : ∀ lam ∈ Λ, 0 ≤ lam)
    (hpenZero : ∀ lam ∈ Λ, pen lam 0 = 0)
    (hpenNonneg : ∀ lam ∈ Λ, ∀ t : ℝ, 0 ≤ t → 0 ≤ pen lam t) :
    {result : Set (ℝ × (Fin N → ℝ) × Setoid (Fin N)) //
      ∀ (lam : ℝ) (ω : Fin N → ℝ) (partition : Setoid (Fin N)),
        (lam, ω, partition) ∈ result ↔
          lam ∈ Λ ∧ IsClipFit ρ v (pen lam) ω ∧ select lam ω ∧
          ∃ merge : Fin N → Fin N,
            IsSmallClusterMerge ω merge ∧ partition = Setoid.ker (ω ∘ merge)}

end WantedExt.Biology.PenalizedPairwiseDifferenceClusteringWanted
