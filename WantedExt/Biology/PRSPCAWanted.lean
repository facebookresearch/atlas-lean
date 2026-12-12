/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Principal-component aggregation of polygenic scores -/

@[expose] public section

namespace WantedExt.Biology.PRSPCAWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

/-- The matrix of columnwise standardized polygenic scores. -/
noncomputable def standardizedScores {N K : ℕ} (S : Matrix (Fin N) (Fin K) ℝ)
    (μ σ : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  fun i k => (S i k - μ k) / σ k

/-- A unit loading maximizing the sum of squared projections of a centered score matrix.
Ties between leading principal components are permitted. -/
def IsFirstPC {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) (w : Fin K → ℝ) : Prop :=
  (∑ k, w k ^ 2) = 1 ∧
    IsMaxOn (fun v : Fin K → ℝ => ∑ i, (Z *ᵥ v) i ^ 2)
      {v | (∑ k, v k ^ 2) = 1} w

/-- The smallest association p-value across the settings, with selection repeated on `y`. -/
noncomputable def bestPValue {N K : ℕ} (hK : 0 < K)
    (Z : Matrix (Fin N) (Fin K) ℝ)
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K => test (fun i => Z i k) y)

/-- The exhaustive permutation p-value for the selected minimum p-value.
All phenotype permutations, including the identity, are counted; ties are included. -/
noncomputable def permutationPValue {N K : ℕ} (hK : 0 < K)
    (Z : Matrix (Fin N) (Fin K) ℝ)
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin N))

/-- **PRS-PCA.** Pruning and thresholding retain the source-GWAS estimate at each surviving
SNP and assign zero otherwise. Standardize each resulting PRS using its sample mean and
sample standard deviation (denominator `N - 1`), assumed positive, and choose a unit first
principal-component loading from that matrix alone. Its projection is an affine polygenic
score with SNP weights `∑ k, w k * β j k / σ k` and centering offset
`-∑ k, w k * μ k / σ k`.

The source estimates, clumping decisions, thresholds and target genotypes are fixed here;
only the target phenotype is random under the null law `ν`. Thus `choose` has no phenotype
argument, including for tie-breaking. Given a measurable, calibrated association test for
each fixed score, the single PRS-PC1 test controls type I error at the nominal level,
without a correction over the settings. This does not assert calibration for arbitrary tests.

Selecting the smallest setting p-value can inflate type I error: with more than one
independent uniform null p-value, its rejection probability at each level α with 0 < α < 1 is
`1 - (1 - α) ^ K > α`.
This is an exact instance of the selection problem, not an independence assumption on PRS
settings in general; identical settings need not cause strict inflation. Under a
permutation-invariant null phenotype law, exhaustive permutation calibration that repeats
the selection controls type I error, including dependent settings and ties.

Source: B. J. Coombes, A. Ploner, S. E. Bergen et al., "A principal component approach to
improve association testing with polygenic risk scores", Genetic Epidemiology 44 (2020),
Methods, "Polygenic risk scores" and "PRS-PCA approach" (authors' preprint version),
https://doi.org/10.1002/gepi.22339, PMCID PMC7722089.
The imported `GenomicPrediction.PRSModel.accuracySq` retains its ratio-of-expectations
meaning; this finite-sample PCA transformation introduces no new accuracy definition. -/
public theorem_wanted prsPC1_representation_and_testing
    (N J K : ℕ) (hN : 2 ≤ N) (hK : 0 < K)
    (G : Matrix (Fin N) (Fin J) (Fin 3))
    (βHat p : Fin J → ℝ) (threshold : Fin K → ℝ)
    (retained : Fin J → Fin K → Bool) (β : Matrix (Fin J) (Fin K) ℝ)
    (hβ : ∀ j k, β j k =
      if retained j k = true ∧ p j ≤ threshold k then βHat j else 0)
    (S : Matrix (Fin N) (Fin K) ℝ)
    (hS : S = Matrix.of (fun i j => ((G i j).val : ℝ)) * β)
    (μ σ : Fin K → ℝ)
    (hμ : ∀ k, μ k = Finset.univ.expect (fun i => S i k))
    (hσ : ∀ k, σ k = Real.sqrt ((∑ i, (S i k - μ k) ^ 2) / ((N : ℝ) - 1)))
    (hσpos : ∀ k, 0 < σ k)
    (choose : Matrix (Fin N) (Fin K) ℝ → Fin K → ℝ)
    (hpc : IsFirstPC (standardizedScores S μ σ) (choose (standardizedScores S μ σ)))
    (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (htest : ∀ s, Measurable (test s))
    (hcal : ∀ s α, α ∈ Set.Icc (0 : ℝ) 1 →
      ν {y | test s y ≤ α} ≤ ENNReal.ofReal α) :
    let Z := standardizedScores S μ σ
    let w := choose Z
    (∀ i, (Z *ᵥ w) i =
      (∑ j, ((G i j).val : ℝ) * (∑ k, w k * β j k / σ k)) -
        ∑ k, w k * μ k / σ k) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      ν {y | test (Z *ᵥ w) y ≤ α} ≤ ENNReal.ofReal α) ∧
    ((1 < K ∧
        (∀ k, HasLaw (test (fun i => Z i k))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) ν) ∧
        iIndepFun (fun k => test (fun i => Z i k)) ν) →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ν.real {y | bestPValue hK Z test y ≤ α} = 1 - (1 - α) ^ K ∧
          α < ν.real {y | bestPValue hK Z test y ≤ α}) ∧
    ((∀ π : Equiv.Perm (Fin N),
        MeasurePreserving (fun y i => y (π i)) ν ν) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ν {y | permutationPValue hK Z test y ≤ α} ≤ ENNReal.ofReal α)

end WantedExt.Biology.PRSPCAWanted
