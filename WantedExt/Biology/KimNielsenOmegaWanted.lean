/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Data.Nat.Choose.Basic

/-! # Kim–Nielsen omega statistic for a selective sweep -/

@[expose] public section

namespace WantedExt.Biology.KimNielsenOmegaWanted

open MathlibExt.Biology.PopulationGenetics.Linkage
open scoped BigOperators

/-- The empirical two-locus gamete law of an equally weighted haplotype sample. -/
noncomputable def sampleGameteLaw {n S : ℕ} (sample : Fin n → Fin S → Bool)
    (i j : Fin S) (g : Bool × Bool) : ℝ :=
  ((Finset.univ.filter fun k : Fin n => (sample k i, sample k j) = g).card : ℝ) / n

/-- Squared allelic correlation `D² / (p(1-p)q(1-q))` for two sampled loci,
using the existing linkage disequilibrium and marginal frequencies. -/
noncomputable def squaredAllelicCorrelation {n S : ℕ} (sample : Fin n → Fin S → Bool)
    (i j : Fin S) : ℝ :=
  let x := sampleGameteLaw sample i j
  let p := alleleFreqFst x true
  let q := alleleFreqSnd x true
  linkageDiseq x ^ 2 / (p * (1 - p) * q * (1 - q))

/-- Splits leaving at least two of the `S` sites on each side. -/
def Split (S : ℕ) := {ℓ : ℕ // 2 ≤ ℓ ∧ ℓ ≤ S - 2}

/-- Sites on the left of the split; index `i : Fin S` denotes physical site `i + 1`. -/
def leftSites (S ℓ : ℕ) : Finset (Fin S) :=
  Finset.univ.filter fun i => i.val < ℓ

/-- Sites on the right of the split, in the same physical order. -/
def rightSites (S ℓ : ℕ) : Finset (Fin S) :=
  Finset.univ.filter fun i => ℓ ≤ i.val

/-- Sum of squared correlations over unordered distinct pairs in one side. -/
noncomputable def sideLD {n S : ℕ} (sample : Fin n → Fin S → Bool)
    (sites : Finset (Fin S)) : ℝ :=
  ∑ i ∈ sites, ∑ j ∈ sites, if i < j then squaredAllelicCorrelation sample i j else 0

/-- Sum of squared correlations over pairs with one site on each side. -/
noncomputable def acrossLD {n S : ℕ} (sample : Fin n → Fin S → Bool) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ leftSites S ℓ, ∑ j ∈ rightSites S ℓ, squaredAllelicCorrelation sample i j

/-- **Kim–Nielsen omega statistic.** For `S ≥ 4` segregating sites in physical order,
`result.1 ℓ` is the pooled average squared correlation within the left and right sides,
divided by the average squared correlation across them. The pair counts are
`choose ℓ 2 + choose (S - ℓ) 2` and `ℓ * (S - ℓ)`, respectively.
`result.2` is the maximum over every split `2 ≤ ℓ ≤ S - 2`, attained at a supplied split.

The finite nonempty sample is encoded by `Fin n` and `hn`; `hseg` requires both alleles
at every site. The empirical laws are therefore normalized and nonnegative, and both
marginal variances are positive. This states the finite-valued statistic on windows
whose across-side LD sum is positive at every admissible split (`hcross`), so no ratio
uses real division's value at zero; no convention for zero across-side LD is imposed.

Large maxima, calibrated against neutral coalescent simulations with matching demography,
provide evidence of a recent selective sweep near a maximizing split. This statistical
interpretation supplies neither a universal threshold nor a deterministic implication.

Source: Y. Kim and R. Nielsen, "Linkage disequilibrium as a signature of selective sweeps",
Genetics 167 (2004), 1513–1524, https://doi.org/10.1534/genetics.103.025387. -/
public def_wanted omegaStatistic {n S : ℕ} (sample : Fin n → Fin S → Bool)
    (hS : 4 ≤ S) (hn : 0 < n)
    (hseg : ∀ i : Fin S, ∃ a b : Fin n, sample a i ≠ sample b i)
    (hcross : ∀ ℓ : Split S, 0 < acrossLD sample ℓ.val) :
    { result : (Split S → ℝ) × ℝ //
      (∀ ℓ : Split S, result.1 ℓ =
        (((Nat.choose ℓ.val 2 + Nat.choose (S - ℓ.val) 2 : ℕ) : ℝ)⁻¹ *
          (sideLD sample (leftSites S ℓ.val) + sideLD sample (rightSites S ℓ.val))) /
          (((ℓ.val * (S - ℓ.val) : ℕ) : ℝ)⁻¹ * acrossLD sample ℓ.val)) ∧
      ∃ ℓ : Split S, result.2 = result.1 ℓ ∧
        ∀ k : Split S, result.1 k ≤ result.2 }

end WantedExt.Biology.KimNielsenOmegaWanted
