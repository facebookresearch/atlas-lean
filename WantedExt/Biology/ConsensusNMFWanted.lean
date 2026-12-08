/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ConsensusNMF

/-! # Consensus NMF for gene expression programs -/

@[expose] public section

namespace WantedExt.Biology.ConsensusNMFWanted

open Domains.Biology.Omics.ConsensusNMF
open Cslib.MachineLearning.Clustering (retained)
open Cslib.MachineLearning.KMeans (CentroidPartition)
open Convexity.StdSimplex (normalizeWeightsOrZero)
open MathlibExt.Probability.FiniteProbability (sampleVarUnbiased)

/-- Cell usages, their fractions, all-gene TPM programs, and stability/error diagnostics. -/
structure Result (I K M : Type*) where
  /-- Nonnegative least-squares coefficients before cell-wise normalization. -/
  usage : I → K → ℝ
  /-- Cell-wise usage fractions. -/
  fractions : I → K → ℝ
  /-- Refit programs on all genes, indexed gene first. -/
  spectra : M → K → ℝ
  /-- Mean silhouette and Frobenius reconstruction error at the supplied rank. -/
  diagnostics : Option ℝ × ℝ

/-- Consensus NMF for gene expression programs, with supplied outputs of random-seeded NMF
and k-means. Counts are nonnegative; choose any distinct genes with positive sample standard
deviation and divide their counts by that deviation without centering. `nmf s` supplies the replicate factors
for seed `s`, with squared Frobenius error bounded by `ε s` and nonzero program rows.

Stack their unit-ℓ₂ program rows, retaining precisely those whose mean distance to the `L`
nearest other rows is strictly below `τ`, where `L = ρ R` and `0 < ρ ≤ 1`. The supplied
partition `A` has nonempty clusters with arithmetic centroids and nearest-center assignments;
ties are allowed. Consensus programs are gene-wise midpoint medians, normalized to unit ℓ₁
mass. Fit nonnegative usages per cell, normalize them to sum to one, then hold these fractions
fixed while refitting nonnegative programs per gene against all-gene TPM.

Positive median mass and positive overlap of each cell with some consensus program are
explicit admissibility conditions for the two normalizations. The latter excludes zero-mass
NNLS fits. Neighbors exclude the row itself and retain duplicate observations. An even-sized
cluster uses the average of its two middle coordinate values.

For rank assessment, supply a partition `B` of all stacked rows for which every cluster's
coordinatewise median has positive total mass, and a nonnegative least-squares fit
`diagnosticFit` for its normalized programs. Return their silhouette and Frobenius error. Instantiate `K = Fin k` across candidate
ranks and inspect these diagnostics together; no automatic choice of rank is prescribed.
Silhouette is `none` outside its domain of two or more occupied clusters and fewer clusters
than observations. Seeds and solver outputs are inputs; no distribution, convergence,
uniqueness, or global k-means optimum is asserted.

Kotliar et al. select the most over-dispersed genes by v-score and run NMF with random
initialization. The error bounds on supplied factors and the positive-mass and overlap
conditions are assumptions of this formulation, not guarantees of that solver.

Source: D. Kotliar, A. Veres, M. A. Nagy et al., "Identifying gene expression programs of
cell-type identity and cellular activity with single-cell RNA-Seq", eLife 8 (2019), e43803,
Materials and methods, "Data preprocessing", "Consensus non-negative matrix factorization
(cNMF)" and "Choosing the number of components", https://doi.org/10.7554/eLife.43803. -/
public def_wanted consensusNMF
    (I J K M : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty M]
    (R : ℕ) (C : I → M → NNReal)
    (genes : J ↪ {m // 0 < Real.sqrt (sampleVarUnbiased fun i => (C i m : ℝ))})
    (ε : ℕ → ℝ) (seeds : Fin R → ℕ)
    (nmf : (s : ℕ) → Replicate (K := K)
      (fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)) (ε s))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ 1)
    (L : {n : ℕ // 0 < n ∧ n ≤ R ∧ n < Fintype.card (Fin R × K)})
    (hL : (L.val : ℝ) = ρ * R) (τ : ℝ)
    (A : CentroidPartition (stacked fun r : Fin R => (nmf (seeds r)).spectra)
      (retained (stacked fun r : Fin R => (nmf (seeds r)).spectra)
        ⟨L.val, L.property.1, L.property.2.2⟩ (Set.Iio τ)) K)
    (hmass : ∀ k, 0 < ∑ j, consensus A k j)
    (hoverlap : ∀ i, ∃ k, 0 < ∑ j,
      scaledCounts (fun i g => (C i g : ℝ)) i (genes j) * programs A k j)
    (B : {B : CentroidPartition (stacked fun r : Fin R => (nmf (seeds r)).spectra)
      Finset.univ K // ∀ k, 0 < ∑ j, consensus B k j})
    (diagnosticFit : {U : I → K → ℝ // ∀ i, 0 ≤ U i ∧
      IsMinOn (residual (programs B.val)
        (fun j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j))) (Set.Ici 0) (U i)}) :
    {out : Result I K M //
      IsConsensusNMF C genes (fun r => nmf (seeds r)) L τ A out.usage out.spectra ∧
      (∀ k, (∀ j, 0 ≤ programs A k j) ∧ ∑ j, programs A k j = 1) ∧
      (∀ i, 0 < ∑ k, out.usage i k) ∧
      (∀ i, out.fractions i = normalizeWeightsOrZero (out.usage i)) ∧
      (∀ i, (∀ k, 0 ≤ out.fractions i k) ∧ ∑ k, out.fractions i k = 1) ∧
      out.diagnostics = rankDiagnostics (fun r => nmf (seeds r)) B diagnosticFit}

end WantedExt.Biology.ConsensusNMFWanted
