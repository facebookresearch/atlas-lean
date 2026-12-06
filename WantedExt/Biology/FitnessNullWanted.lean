/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Statistics.MultipleTesting.Holm
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace WantedExt.Biology.FitnessNullWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal ENNReal BigOperators

/-- Sum the counts at the `N` usable TA sites, conditional on fitness.
The empty sum is zero. -/
noncomputable def totalCountKernel {N : ℕ} (κ : Kernel ℝ (Fin N → ℕ)) : Kernel ℝ ℕ :=
  κ.map (fun counts => ∑ i, counts i)

/-- The marginal null count law obtained from a fitness law and a supplied conditional
site-count kernel. The kernel's values at fitness greater than one remain model data. -/
noncomputable def nullCountLaw {N : ℕ} (fitnessLaw : Measure ℝ)
    (κ : Kernel ℝ (Fin N → ℕ)) : Measure ℕ :=
  totalCountKernel κ ∘ₘ fitnessLaw

/-- Adjusted p-values, capped at one, obtained by inverting Holm's rejection procedure
when `useHolm = true`, or Benjamini–Hochberg's procedure otherwise. For p-values in `[0,1]`,
this is the usual adjusted p-value: the infimum of rejection levels, capped at one.
Including one makes the defining set nonempty even when Holm never rejects a gene at a
level in `[0,1]`. Strict comparison with a significance level preserves the boundary rule. -/
noncomputable def adjustedPValues {m : ℕ} (useHolm : Bool) (p : Fin m → ℝ)
    (g : Fin m) : ℝ :=
  sInf (insert (1 : ℝ) {α | α ∈ Icc (0 : ℝ) 1 ∧
    g ∈ if useHolm then holmRejections α p else bhRejections α p})

/-- **FiTnEss null model and essentiality workflow.** In each of two mariner Tn-Seq
datasets, `sites r g` is the number of usable TA insertion sites of gene `g`, and
`reads r g` is the total number of reads mapped to those sites. The nonessential-gene
fitness law is positive and its reciprocal has lognormal law with log-mean `μ` and
log-variance `σ²`. For `0 < p ≤ 1`, the conditional joint site-count law is the product
of geometric laws on the natural numbers including zero, with success probability `p`.
The same site law is used for every site count; independence is conditional on fitness.
Its sum has the displayed negative-binomial mass for positive site counts. For zero
sites it is the point mass at zero, avoiding subtraction in the displayed formula.

The marginal count law is the supplied-kernel mixture called a
"lognormal − negative binomial distribution" by the source. The source does not specify
the treatment of `p > 1`: `κ` is supplied, and `hgeometric` constrains it only on
`0 < p ≤ 1`. No truncation, renormalization, clamping, or particular extension is chosen.
Kernels specify conditional laws without conditioning on zero-probability singletons.

`fit` is a supplied fitting rule, applied separately to each dataset's multiset of
site/read pairs in the nonempty training set. The training genes are confidently
nonessential and in a supplied upper part of the reads-per-gene distribution.
Neither an estimator nor a numerical cutoff is specified by the source.
Raw p-values are inclusive lower tails of the marginal null with the matching site
count. Holm–Bonferroni or Benjamini–Hochberg adjusts across all `m` genes in each
dataset. A gene is essential exactly when both adjusted p-values are strictly less
than `0.05`. No error-control guarantee for the fitted p-values is asserted.

Source: B. E. Poulsen, R. Yang, A. E. Clatworthy et al., "Defining the core essential
genome of Pseudomonas aeruginosa", PNAS 116 (2019),
https://doi.org/10.1073/pnas.1900570116, Results "FiTnEss: A Statistical Model to
Identify Essential Genes" and Materials and Methods. -/
theorem_wanted fitness_null_and_testing (m : ℕ)
    (sites reads : Fin 2 → Fin m → ℕ)
    (confidentlyNonessential training : Fin 2 → Finset (Fin m))
    (upperPart : Fin 2 → Set ℕ)
    (hupper : ∀ r, IsUpperSet (upperPart r))
    (htraining : ∀ r, (training r).Nonempty ∧
      ∀ g ∈ training r, g ∈ confidentlyNonessential r ∧ reads r g ∈ upperPart r)
    (fit : Multiset (ℕ × ℕ) → ℝ × ℝ≥0)
    (parameters : Fin 2 → ℝ × ℝ≥0)
    (hfit : ∀ r, parameters r =
      fit ((training r).val.map (fun g => (sites r g, reads r g))))
    (fitnessLaw : Fin 2 → Measure ℝ)
    [∀ r, IsProbabilityMeasure (fitnessLaw r)]
    (hpositive : ∀ r, ∀ᵐ p ∂fitnessLaw r, 0 < p)
    (hreciprocal : ∀ r, HasLaw (fun p : ℝ => 1 / p)
      (logNormalMeasure (parameters r).1 ((parameters r).2 ^ 2)) (fitnessLaw r))
    (κ : (r : Fin 2) → (N : ℕ) → Kernel ℝ (Fin N → ℕ))
    [∀ r N, IsMarkovKernel (κ r N)]
    (hgeometric : ∀ r N (p : unitInterval), 0 < (p : ℝ) →
      κ r N (p : ℝ) = Measure.pi (fun _ : Fin N => geometricMeasure p))
    (useHolm : Bool) :
    (∀ r N (p : unitInterval), 0 < (p : ℝ) → 0 < N → ∀ n : ℕ,
      totalCountKernel (κ r N) (p : ℝ) {n} =
        ((n + N - 1).choose n : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) ^ N) *
          ENNReal.ofReal ((1 - (p : ℝ)) ^ n)) ∧
    (∀ r (p : ℝ), totalCountKernel (κ r 0) p = Measure.dirac 0) ∧
    (∀ r N, IsProbabilityMeasure (nullCountLaw (fitnessLaw r) (κ r N))) ∧
    (∀ r N (A : Set ℕ), MeasurableSet A →
      nullCountLaw (fitnessLaw r) (κ r N) A =
        ∫⁻ p, totalCountKernel (κ r N) p A ∂fitnessLaw r) ∧
    ∃ (raw adjusted : Fin 2 → Fin m → ℝ) (essential : Finset (Fin m)),
      (∀ r g, raw r g = (nullCountLaw (fitnessLaw r) (κ r (sites r g))).real
        (Iic (reads r g))) ∧
      (∀ r, adjusted r = adjustedPValues useHolm (raw r)) ∧
      (∀ r g, raw r g ∈ Icc (0 : ℝ) 1 ∧ adjusted r g ∈ Icc (0 : ℝ) 1) ∧
      (∀ g, g ∈ essential ↔ adjusted 0 g < (0.05 : ℝ) ∧ adjusted 1 g < (0.05 : ℝ))

end WantedExt.Biology.FitnessNullWanted
