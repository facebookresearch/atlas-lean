/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import CSLibExt.Bioinformatics.MutationalSignatures.ARDNMF
public import CSLibExt.MachineLearning.Clustering.CentroidPartition
public import CSLibExt.MachineLearning.Clustering.DistanceDiagnostics
public import CSLibExt.MachineLearning.Factorization.NMF
public import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero
public import MathlibExt.Probability.Statistics.MidpointMedian
import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares

/-!
# Consensus NMF for gene expression programs

`IsConsensusNMF` specifies the usage and all-gene TPM refits for supplied replicate factors
and a clustering of their retained spectra. `exists_consensus_fit` proves conditional attainment,
not convergence of a randomized NMF solver or uniqueness of either fit.

Kotliar, Veres, Nagy, Tabrizi, Hodis, Melton and Sabeti, *Identifying gene expression programs
of cell-type identity and cellular activity with single-cell RNA-Seq*, eLife **8** (2019),
e43803, doi:10.7554/eLife.43803, Materials and methods: “Data preprocessing”, “Consensus
non-negative matrix factorization (cNMF)” and “Choosing the number of components”.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ConsensusNMF

open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)
open Cslib.MachineLearning.Clustering (localDensity localDensity_relabel retained meanSilhouette)
open Cslib.MachineLearning.KMeans (CentroidPartition)
open Cslib.MachineLearning.NMF (objective)
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_nonneg
  sum_normalizeWeightsOrZero)

/-- Sample standard deviation for gene `j`: `√(∑ᵢ (Cᵢⱼ − μⱼ)² / (n − 1))`, where `n` is
its number of cells and `μⱼ = ∑ᵢ Cᵢⱼ / n`. For `n ≤ 1` the value is zero. -/
def geneSD {I J : Type*} [Fintype I] (C : I → J → ℝ) (j : J) : ℝ :=
  let μ := (∑ i, C i j) / Fintype.card I
  Real.sqrt ((∑ i, (C i j - μ) ^ 2) / (Fintype.card I - 1 : ℕ))

/-- For a selected gene `j` with `geneSD C j > 0`, the input to NMF is `Cᵢⱼ / geneSD C j`,
without subtracting the mean or dividing by a cell's total counts. -/
def scaledCounts {I J : Type*} [Fintype I] (C : I → J → ℝ)
    (i : I) (j : {j // 0 < geneSD C j}) : ℝ := C i j / geneSD C j.val

/-- If every count is nonnegative and the chosen gene has positive sample standard deviation,
then its scaled count `Cᵢⱼ / geneSD C j` is nonnegative at every cell. -/
theorem scaledCounts_nonneg {I J : Type*} [Fintype I] {C : I → J → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (i : I) (j : {j // 0 < geneSD C j}) :
    0 ≤ scaledCounts C i j := div_nonneg (hC i j) j.property.le

/-- Squared residual `∑ⱼ (xⱼ − ∑ₖ uₖ Gₖⱼ)²` of a cell with expression `x`, usage `u` and
fixed program spectra `G`. The prediction is one row of the NMF reconstruction `recon`. -/
def residual {K J : Type*} [Fintype K] [Fintype J] (G : K → J → ℝ) (x : J → ℝ)
    (u : K → ℝ) : ℝ := ∑ j, (x j - recon (fun _ : Unit => u) G () j) ^ 2

private theorem exists_usage {K J : Type*} [Fintype K] [Fintype J] (G : K → J → ℝ)
    (hG : ∀ k j, 0 ≤ G k j) (x : J → ℝ) :
    ∃ u : K → ℝ, 0 ≤ u ∧ IsMinOn (residual G x) (Set.Ici 0) u := by
  let e := (Fintype.equivFin J).symm
  let A : Matrix (Fin (Fintype.card J)) K ℝ := fun i k => G k (e i)
  have same : Cslib.MachineLearning.LeastSquares.rss A (x ∘ e) = residual G x := by
    funext u
    rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum, residual, ← e.sum_comp
      (fun j => (x j - recon (fun _ : Unit => u) G () j) ^ 2)]
    simp only [A, Function.comp_apply, Matrix.mulVec, dotProduct, recon, mul_comm]
  simpa only [same] using Cslib.MachineLearning.LeastSquares.exists_nnls A
    (fun i k => hG k (e i)) (x ∘ e)

/-- Supplied factors of one replicate on a common `X`: `U,G ≥ 0`, each program row is
nonzero, and `∑ᵢⱼ (Xᵢⱼ − (UG)ᵢⱼ)² ≤ ε`. This does not certify a seed, solver, or optimum. -/
structure Replicate {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (X : I → J → ℝ) (ε : ℝ) where
  /-- The cell-by-program coefficients `Uᵢₖ`. -/
  usage : I → K → ℝ
  /-- The program-by-gene coefficients `Gₖⱼ`. -/
  spectra : K → J → ℝ
  /-- `Uᵢₖ ≥ 0` at every cell and program. -/
  usage_nonneg : ∀ i k, 0 ≤ usage i k
  /-- `Gₖⱼ ≥ 0` at every program and gene. -/
  spectra_nonneg : ∀ k j, 0 ≤ spectra k j
  /-- Every row `Gₖ` is nonzero, so it has a direction. -/
  spectra_ne_zero : ∀ k, spectra k ≠ 0
  /-- The squared Frobenius objective `∑ᵢⱼ (Xᵢⱼ − ∑ₖ Uᵢₖ Gₖⱼ)²` is at most `ε`. -/
  error_le : objective (Matrix.of X) (Matrix.of usage) (Matrix.of spectra) ≤ ε

/-- The stacked row indexed by `(r,k)` is `Gᵣₖ / ‖Gᵣₖ‖₂`: it has unit ℓ₂ norm for a
nonzero spectrum; a zero row maps to zero. Equal rows retain distinct indices. -/
def stacked {R K J : Type*} [Fintype J] (G : R → K → J → ℝ) (p : R × K) :
    EuclideanSpace ℝ J := NormedSpace.normalize (WithLp.toLp 2 (G p.1 p.2))

/-- If `Gᵣₖ ≠ 0`, then `‖stacked G (r,k)‖₂ = 1`. -/
theorem norm_stacked {R K J : Type*} [Fintype J] {G : R → K → J → ℝ} (p : R × K)
    (h : G p.1 p.2 ≠ 0) : ‖stacked G p‖ = 1 :=
  NormedSpace.norm_normalize (fun e => h (congrArg WithLp.ofLp e))

/-- If `Gᵣₖⱼ ≥ 0` for every entry, each normalized stacked coordinate is nonnegative. -/
theorem stacked_nonneg {R K J : Type*} [Fintype J] {G : R → K → J → ℝ}
    (h : ∀ r k j, 0 ≤ G r k j) (p : R × K) (j : J) : 0 ≤ stacked G p j :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h p.1 p.2 j)

/-- Replacing `Gᵣₖ` by `aᵣₖ Gᵣ,πᵣ(k)` with all `aᵣₖ > 0` and each `πᵣ` a permutation gives
the original stacked row at `(r,πᵣ(k))`, even when the row is zero. -/
theorem stacked_relabel_rescale {R K J : Type*} [Fintype J] (G : R → K → J → ℝ)
    (π : R → Equiv.Perm K) (a : R → K → ℝ) (ha : ∀ r k, 0 < a r k) (p : R × K) :
    stacked (fun r k => a r k • G r (π r k)) p = stacked G (Equiv.prodCongrRight π p) := by
  unfold stacked
  rw [WithLp.toLp_smul, NormedSpace.normalize_smul_of_pos (ha _ _)]
  rfl

/-- For `0 < L < |R × K|`, rescaling by positive `aᵣₖ` and permuting by `πᵣ` sends the
mean of the `L` nearest other stacked-row distances at `(r,k)` to the old mean at `(r,πᵣ(k))`. -/
theorem density_relabel_rescale {R K J : Type*} [Fintype R] [Fintype K] [Fintype J]
    (G : R → K → J → ℝ) (π : R → Equiv.Perm K) (a : R → K → ℝ) (ha : ∀ r k, 0 < a r k)
    (L) (p : R × K) :
    localDensity (stacked (fun r k => a r k • G r (π r k))) L p =
      localDensity (stacked G) L (Equiv.prodCongrRight π p) := by
  have h : stacked (fun r k => a r k • G r (π r k)) = stacked G ∘ Equiv.prodCongrRight π :=
    funext (stacked_relabel_rescale G π a ha)
  rw [h, localDensity_relabel]

/-- For cluster `k` and gene `j`, take the midpoint median of `Xₚⱼ` over retained indices
labelled `k`. Each index counts once, so identical values are counted with multiplicity. -/
def consensus {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J} {keep : Finset P}
    (A : CentroidPartition X keep K) (k : K) (j : J) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun p => A.label p = k)).val.map (fun p => X p.val j)).midpointMedian

/-- If every `Xₚⱼ ≥ 0`, then the median consensus coordinate of every cluster and gene is ≥ 0. -/
theorem consensus_nonneg {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J}
    {keep : Finset P} (A : CentroidPartition X keep K) (h : ∀ p j, 0 ≤ X p j) (k : K) (j : J) :
    0 ≤ consensus A k j := by
  apply Multiset.midpointMedian_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
  exact h _ _

/-- The fixed consensus program has coordinates `medianₖⱼ / ∑ⱼ′ medianₖⱼ′`. For nonnegative
spectra with positive median mass this gives unit ℓ₁ norm; a zero-mass row stays zero. -/
def programs {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J} {keep : Finset P}
    (A : CentroidPartition X keep K) (k : K) : J → ℝ := normalizeWeightsOrZero (consensus A k)

/-- For nonnegative raw counts on *all* genes `M`, per-cell TPM at `m` is
`10⁶ · Cᵢₘ / ∑ₘ′ Cᵢₘ′`; a zero library gives zero. Restrict targets only after scaling. -/
def tpm {I M : Type*} [Fintype M] (C : I → M → ℝ) (i : I) (m : M) : ℝ :=
  10 ^ 6 * normalizeWeightsOrZero (C i) m

/-- **Consensus NMF for gene expression programs.** Given finite nonnegative counts, an injection
of selected positive-SD genes, and `R` replicate factorizations of their uncentered scaled
counts, stack unit-ℓ₂ spectra and keep rows with mean distance to the `L` nearest other rows
strictly below `τ`, where `0 < L ≤ R` and `L < R · |K|`. Use the supplied nearest-centroid
partition of these rows into `|K|` nonempty clusters. Each gene-wise cluster median row must
have positive mass. Fix its ℓ₁-normalization `P`. Each cell's `Uᵢ ≥ 0` must minimize
`∑ⱼ (Cᵢⱼ / SDⱼ − ∑ₖ Uᵢₖ Pₖⱼ)²`. Put `Fᵢₖ = Uᵢₖ / ∑ₗ Uᵢₗ` (zero for zero mass). With `F` fixed,
each raw gene's `Gₘ ≥ 0` must minimize `∑ᵢ (TPMᵢₘ − ∑ₖ Fᵢₖ Gₘₖ)²`, both fits over the
nonnegative orthant. Replicates and clustering are inputs, not asserted solver outcomes. -/
def IsConsensusNMF {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    {R : ℕ} (C : I → M → NNReal) (genes : J ↪ {m // 0 < geneSD (fun i g => (C i g : ℝ)) m})
    {ε : Fin R → ℝ} (runs : (r : Fin R) → Replicate (K := K)
      (fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)) (ε r))
    (L : {n : ℕ // 0 < n ∧ n ≤ R ∧ n < Fintype.card (Fin R × K)}) (τ : ℝ)
    (A : CentroidPartition (stacked fun r => (runs r).spectra)
      (retained (stacked fun r => (runs r).spectra) ⟨L.val, L.property.1, L.property.2.2⟩
        (Set.Iio τ)) K) (U : I → K → ℝ) (G : M → K → ℝ) : Prop :=
  (∀ k, 0 < ∑ j, consensus A k j) ∧
    (∀ i, 0 ≤ U i ∧ IsMinOn (residual (programs A)
      (fun j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j))) (Set.Ici 0) (U i)) ∧
    ∀ m, 0 ≤ G m ∧ IsMinOn (residual (fun k i => normalizeWeightsOrZero (U i) k)
      (fun i => tpm (fun i g => (C i g : ℝ)) i m)) (Set.Ici 0) (G m)

/-- Under the replicate, neighbor-count and clustering hypotheses of `IsConsensusNMF`, if
every cluster median has positive mass then both NNLS fits exist. Each fixed program sums to
one; usage fractions are nonnegative and sum to one for every cell of positive fitted mass.
Neither uniqueness nor positive usage for an unexpressed cell is asserted. -/
theorem exists_consensus_fit {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    {R : ℕ} (C : I → M → NNReal) (genes : J ↪ {m // 0 < geneSD (fun i g => (C i g : ℝ)) m})
    {ε : Fin R → ℝ} (runs : (r : Fin R) → Replicate (K := K)
      (fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)) (ε r))
    (L : {n : ℕ // 0 < n ∧ n ≤ R ∧ n < Fintype.card (Fin R × K)}) (τ : ℝ)
    (A : CentroidPartition (stacked fun r => (runs r).spectra)
      (retained (stacked fun r => (runs r).spectra) ⟨L.val, L.property.1, L.property.2.2⟩
        (Set.Iio τ)) K) (hmass : ∀ k, 0 < ∑ j, consensus A k j) :
    (∀ k, ∑ j, programs A k j = 1) ∧ ∃ (U : I → K → ℝ) (G : M → K → ℝ),
      IsConsensusNMF C genes runs L τ A U G ∧ ∀ i, 0 ≤ normalizeWeightsOrZero (U i) ∧
        (0 < ∑ k, U i k → ∑ k, normalizeWeightsOrZero (U i) k = 1) := by
  refine ⟨fun k => sum_normalizeWeightsOrZero (hmass k).ne', ?_⟩
  have hg (k j) : 0 ≤ programs A k j := normalizeWeightsOrZero_nonneg
    (consensus_nonneg A (stacked_nonneg (fun r => (runs r).spectra_nonneg)) k) j
  choose U hU hm using fun i => exists_usage (programs A) hg
    (fun j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j))
  have hf (k i) : 0 ≤ normalizeWeightsOrZero (U i) k := normalizeWeightsOrZero_nonneg (hU i) k
  choose G hG hn using fun m => exists_usage _ hf (fun i => tpm (fun i g => (C i g : ℝ)) i m)
  exact ⟨U, G, ⟨hmass, fun i => ⟨hU i, hm i⟩, fun m => ⟨hG m, hn m⟩⟩,
    fun i => ⟨fun k => hf k i, fun h => sum_normalizeWeightsOrZero h.ne'⟩⟩

/-- At a candidate rank, cluster *all* normalized replicate spectra without filtering; assume
positive median mass per cluster and an NNLS usage `U` for the fixed consensus `P`. Return
the mean row silhouette (undefined outside `2 ≤ occupied labels < rows`) and the Frobenius
error `√(∑ᵢⱼ (Xᵢⱼ − (UP)ᵢⱼ)²)`. Neither quantity alone selects a rank. -/
def rankDiagnostics {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    {X : I → J → ℝ} {ε : R → ℝ} (runs : (r : R) → Replicate (K := K) X (ε r))
    (A : {A : CentroidPartition (stacked fun r => (runs r).spectra) Finset.univ K //
      ∀ k, 0 < ∑ j, consensus A k j})
    (fit : {U : I → K → ℝ // ∀ i, 0 ≤ U i ∧
      IsMinOn (residual (programs A.val) (X i)) (Set.Ici 0) (U i)}) : Option ℝ × ℝ :=
  (meanSilhouette (stacked fun r => (runs r).spectra)
      (fun p => A.val.label ⟨p, Finset.mem_univ p⟩),
    Real.sqrt (objective (Matrix.of X) (Matrix.of fit.val) (Matrix.of (programs A.val))))

end Domains.Biology.Omics.ConsensusNMF
