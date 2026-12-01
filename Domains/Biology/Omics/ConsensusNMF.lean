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
public import CSLibExt.MachineLearning.KMeans

/-!
# Consensus NMF for gene expression programs

Kotliar, Veres, Nagy, Tabrizi, Hodis, Melton and Sabeti, *Identifying gene expression programs
of cell-type identity and cellular activity with single-cell RNA-Seq*, eLife **8** (2019),
e43803, doi:10.7554/eLife.43803, Materials and methods: “Data preprocessing”, “Consensus
non-negative matrix factorization (cNMF)” and “Choosing the number of components”.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ConsensusNMF

open Cslib.Bioinformatics.MutationalSignatures.ARDNMF (recon)

/-- Sample standard deviation of a selected gene across cells (Bessel's correction).
With at most one cell it is zero, so the gene is not retained. -/
def geneSD {I J : Type*} [Fintype I] (C : I → J → ℝ) (j : J) : ℝ :=
  let μ := (∑ i, C i j) / Fintype.card I
  Real.sqrt ((∑ i, (C i j - μ) ^ 2) / (Fintype.card I - 1 : ℕ))

/-- Scale raw counts without centering. The input columns are the preselected genes;
only those of strictly positive sample standard deviation index the result. -/
def scaledCounts {I J : Type*} [Fintype I] (C : I → J → ℝ)
    (i : I) (j : {j // 0 < geneSD C j}) : ℝ := C i j / geneSD C j.val

/-- Scaling preserves nonnegativity, including zero counts. -/
theorem scaledCounts_nonneg {I J : Type*} [Fintype I] {C : I → J → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (i : I) (j : {j // 0 < geneSD C j}) :
    0 ≤ scaledCounts C i j := div_nonneg (hC i j) j.property.le

/-- Squared Euclidean residual of one observation at fixed programs. This is the ATLAS NMF
reconstruction with a single usage row, not a different matrix product. -/
def residual {K J : Type*} [Fintype K] [Fintype J] (G : K → J → ℝ) (x : J → ℝ)
    (u : K → ℝ) : ℝ := ∑ j, (x j - recon (fun _ : Unit => u) G () j) ^ 2

/-- Supplied nonnegative factors for one replicate, with nonzero program rows and a bound on
squared Frobenius error against the common matrix `X`. This is an input contract for
postprocessing, not a certificate of a seeded NMF solver run or of optimality. -/
structure Replicate {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (X : I → J → ℝ) (ε : ℝ) where
  /-- Cell by program usages. -/
  usage : I → K → ℝ
  /-- Program by gene spectra. -/
  spectra : K → J → ℝ
  usage_nonneg : ∀ i k, 0 ≤ usage i k
  spectra_nonneg : ∀ k j, 0 ≤ spectra k j
  /-- A run is usable for directional clustering only when its program rows are nonzero. -/
  spectra_ne_zero : ∀ k, spectra k ≠ 0
  error_le : ∑ i, residual spectra (X i) (usage i) ≤ ε

/-- Vertically stack the normalized spectra, using the pair (replicate, program) as row
index. Equal spectra from different runs are still distinct observations. -/
def stacked {R K J : Type*} [Fintype J] (G : R → K → J → ℝ) (p : R × K) :
    EuclideanSpace ℝ J := NormedSpace.normalize (WithLp.toLp 2 (G p.1 p.2))

/-- A nonzero program lands on the unit sphere; a zero row has no direction. -/
theorem norm_stacked {R K J : Type*} [Fintype J] {G : R → K → J → ℝ} (p : R × K)
    (h : G p.1 p.2 ≠ 0) : ‖stacked G p‖ = 1 :=
  NormedSpace.norm_normalize (fun e => h (congrArg WithLp.ofLp e))

/-- Stacking preserves the nonnegative orthant. -/
theorem stacked_nonneg {R K J : Type*} [Fintype J] {G : R → K → J → ℝ}
    (h : ∀ r k j, 0 ≤ G r k j) (p : R × K) (j : J) : 0 ≤ stacked G p j :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (h p.1 p.2 j)

/-- Independent positive changes of scale disappear; independent permutations of the
factor labels in each replicate only reindex the stacked observations. -/
theorem stacked_relabel_rescale {R K J : Type*} [Fintype J] (G : R → K → J → ℝ)
    (π : R → Equiv.Perm K) (a : R → K → ℝ) (ha : ∀ r k, 0 < a r k) (p : R × K) :
    stacked (fun r k => a r k • G r (π r k)) p = stacked G (Equiv.prodCongrRight π p) := by
  unfold stacked
  rw [WithLp.toLp_smul, NormedSpace.normalize_smul_of_pos (ha _ _)]
  rfl

/-- Average of the smallest `L` distances to *other row indices*, counting ties and duplicate
spectra with multiplicity. `L` is the chosen integer neighbor count (`ρR` in the paper). -/
def localDensity {P J : Type*} [Fintype P] [Fintype J] (X : P → EuclideanSpace ℝ J)
    (L : {n : ℕ // 0 < n ∧ n < Fintype.card P}) (p : P) : ℝ := by
  classical
  let ds := ((Finset.univ.erase p).val.map (fun q => dist (X p) (X q))).sort (· ≤ ·)
  exact (ds.take L.val).sum / L.val

/-- Relabeling rows does not affect their local density, even if distances tie. -/
theorem localDensity_relabel {P J : Type*} [Fintype P] [Fintype J]
    (X : P → EuclideanSpace ℝ J) (e : Equiv.Perm P) (L) (p : P) :
    localDensity (X ∘ e) L p = localDensity X L (e p) := by
  classical
  have h := congrArg Finset.val (Finset.map_erase e.toEmbedding Finset.univ p)
  rw [Finset.map_univ_equiv, Finset.map_val] at h
  simp only [Equiv.toEmbedding_apply] at h
  dsimp only [localDensity, Function.comp_apply]
  rw [← h, Multiset.map_map]
  rfl

/-- Local density on the pooled spectra is invariant under independent positive rescalings
and permutations of each run's factors, with the focal row carried to its new label. -/
theorem density_relabel_rescale {R K J : Type*} [Fintype R] [Fintype K] [Fintype J]
    (G : R → K → J → ℝ) (π : R → Equiv.Perm K) (a : R → K → ℝ) (ha : ∀ r k, 0 < a r k)
    (L) (p : R × K) :
    localDensity (stacked (fun r k => a r k • G r (π r k))) L p =
      localDensity (stacked G) L (Equiv.prodCongrRight π p) := by
  have h : stacked (fun r k => a r k • G r (π r k)) = stacked G ∘ Equiv.prodCongrRight π :=
    funext (stacked_relabel_rescale G π a ha)
  rw [h, localDensity_relabel]

/-- Keep the indices with mean neighbor distance in `cut`. `Set.Iio τ` implements the
strict cutoff displayed in Methods; `Set.Iic τ` instead rejects only distances above `τ`. -/
def retained {P J : Type*} [Fintype P] [Fintype J] (X : P → EuclideanSpace ℝ J)
    (L : {n : ℕ // 0 < n ∧ n < Fintype.card P}) (cut : Set ℝ) : Finset P := by
  classical exact Finset.univ.filter fun p => localDensity X L p ∈ cut

/-- Midpoint of the lower and upper middle order statistics (one value for odd size).
The empty multiset has the bookkeeping value zero, not an observed median. -/
def median (s : Multiset ℝ) : ℝ :=
  let xs := s.sort (· ≤ ·)
  (xs[(s.card - 1) / 2]?.getD 0 + xs[s.card / 2]?.getD 0) / 2

/-- The median of nonnegative observations is nonnegative. -/
theorem median_nonneg {s : Multiset ℝ} (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ median s := by
  have hm (n : ℕ) : 0 ≤ (s.sort (· ≤ ·))[n]?.getD 0 := by
    by_cases hn : n < (s.sort (· ≤ ·)).length
    · rw [List.getElem?_eq_getElem hn]
      exact h _ ((Multiset.mem_sort _).mp (List.getElem_mem hn))
    · simp [List.getElem?_eq_none (by omega : (s.sort (· ≤ ·)).length ≤ n)]
  exact div_nonneg (add_nonneg (hm _) (hm _)) (by norm_num)

/-- A Euclidean k-means assignment of the retained row indices: clusters are nonempty,
and each row is assigned to a nearest arithmetic centroid (ties allowed). This describes
an output of clustering, not a claim that Lloyd iteration finds the global optimum. -/
structure Clustering {P J : Type*} [Fintype J] (X : P → EuclideanSpace ℝ J)
    (keep : Finset P) (K : Type*) where
  /-- The label of each retained observation. -/
  label : {p // p ∈ keep} → K
  onto : Function.Surjective label
  /-- Euclidean centroids, distinguished from the median consensus programs. -/
  center : K → EuclideanSpace ℝ J
  center_eq : ∀ k, letI := Classical.decEq K
    let members := Finset.univ.filter (fun p => label p = k)
    center k = Cslib.MachineLearning.KMeans.centroid (fun p => X p.val) members
  nearest : ∀ p k, dist (X p.val) (center (label p)) ≤ dist (X p.val) (center k)

/-- For labels numbered from zero, the distance comparison is the k-means library's
nearest-center assignment predicate. -/
theorem Clustering.kmeansNearest {P J : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J}
    {keep : Finset P} {n : ℕ} (A : Clustering X keep (Fin n)) :
    Cslib.MachineLearning.KMeans.Nearest (fun p => X p.val) A.center A.label := by
  intro p k
  simpa only [dist_eq_norm] using A.nearest p k

/-- Entrywise median of the retained rows assigned to each program. Indices, rather than
vectors or coordinate values, are filtered so equal observations retain their multiplicity. -/
def consensus {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J} {keep : Finset P}
    (A : Clustering X keep K) (k : K) (j : J) : ℝ := by
  classical
  exact median ((Finset.univ.filter (fun p => A.label p = k)).val.map (fun p => X p.val j))

/-- Nonnegative input spectra give nonnegative consensus coordinates. -/
theorem consensus_nonneg {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J}
    {keep : Finset P} (A : Clustering X keep K) (h : ∀ p j, 0 ≤ X p j) (k : K) (j : J) :
    0 ≤ consensus A k j := by
  apply median_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
  exact h _ _

/-- Divide a nonnegative row by its mass: used for consensus spectra (before the fit) and
usage fractions (after it). A zero row is returned as zero, not as a simplex point. -/
def fractions {K : Type*} [Fintype K] (u : K → ℝ) (k : K) : ℝ := u k / ∑ l, u l

/-- Row normalization preserves nonnegativity. -/
theorem fractions_nonneg {K : Type*} [Fintype K] {u : K → ℝ} (h : ∀ k, 0 ≤ u k) (k : K) :
    0 ≤ fractions u k := div_nonneg (h k) (Finset.sum_nonneg fun l _ => h l)

/-- Positive row mass suffices for the fractions to sum to one. -/
theorem sum_fractions {K : Type*} [Fintype K] {u : K → ℝ} (h : 0 < ∑ k, u k) :
    ∑ k, fractions u k = 1 := by simp only [fractions, ← Finset.sum_div, div_self h.ne']

private theorem residual_continuous {K J : Type*} [Fintype K] [Fintype J]
    (G : K → J → ℝ) (x : J → ℝ) : Continuous (residual G x) := by
  unfold residual recon
  fun_prop

/-- NNLS for a single cell attains its minimum over the whole nonnegative orthant, even
with zero, repeated or linearly dependent program rows. No bound is imposed on usages.
In the sublevel set through zero, each gene bounds the contribution of every program
loading positively on that gene. Coefficients of all-zero programs can be set to zero. -/
theorem exists_nnls {K J : Type*} [Fintype K] [Fintype J] (G : K → J → ℝ)
    (hG : ∀ k j, 0 ≤ G k j) (x : J → ℝ) :
    ∃ u : K → ℝ, 0 ≤ u ∧ IsMinOn (residual G x) (Set.Ici 0) u := by
  classical
  let E := residual G x 0
  let b := fun k => ∑ j, (|x j| + Real.sqrt E) / G k j
  have hterm (k j) : 0 ≤ (|x j| + Real.sqrt E) / G k j :=
    div_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hG k j)
  have hb : (0 : K → ℝ) ≤ b := fun k => Finset.sum_nonneg fun j _ => hterm k j
  have hz : (0 : K → ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩
    (residual_continuous G x).continuousOn
  refine ⟨u, hu.1, fun v hv => ?_⟩
  by_cases he : residual G x v ≤ E
  · let w := fun k => min (v k) (b k)
    have hw : w ∈ Set.Icc 0 b := ⟨fun k => le_min (hv k) (hb k), fun k => min_le_right ..⟩
    have same (j : J) : recon (fun _ : Unit => w) G () j = recon (fun _ : Unit => v) G () j := by
      apply Finset.sum_congr rfl
      intro k _
      rcases (hG k j).eq_or_lt with hg | hg
      · simp [← hg]
      · let y := recon (fun _ : Unit => v) G () j
        have hy : (x j - y) ^ 2 ≤ E := (Finset.single_le_sum
          (f := fun t => (x t - recon (fun _ : Unit => v) G () t) ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ j)).trans he
        have hd : y - x j ≤ Real.sqrt E := Real.le_sqrt_of_sq_le (by rwa [sub_sq_comm])
        have hk : v k * G k j ≤ y := Finset.single_le_sum
          (fun l _ => mul_nonneg (hv l) (hG l j)) (Finset.mem_univ k)
        have hkj : v k ≤ (|x j| + Real.sqrt E) / G k j :=
          (le_div_iff₀ hg).mpr (by linarith [le_abs_self (x j)])
        have hkb : v k ≤ b k := hkj.trans (Finset.single_le_sum
          (fun t _ => hterm k t) (Finset.mem_univ j))
        exact congrArg (· * G k j) (min_eq_left hkb)
    have eqv : residual G x w = residual G x v := by simp only [residual, same]
    exact (hmin hw).trans_eq eqv
  · exact (hmin hz).trans (le_of_not_ge he)

/-- Gene-wise cluster medians, L1-normalized across the selected genes before fitting usages.
A median spectrum can vanish even when every input has unit norm. -/
def programs {P J K : Type*} [Fintype J] {X : P → EuclideanSpace ℝ J} {keep : Finset P}
    (A : Clustering X keep K) (k : K) : J → ℝ := fractions (consensus A k)

/-- Per-cell transcripts per million. `M` must index all raw genes in the denominator,
including those excluded from NMF. Restricting the TPM targets after scaling is valid;
restricting the count matrix before computing this denominator changes the units. -/
def tpm {I M : Type*} [Fintype M] (C : I → M → ℝ) (i : I) (m : M) : ℝ :=
  10 ^ 6 * fractions (C i) m

/-- Conditional postprocessing of supplied nonnegative factors meeting the replicate residual
bounds; this does not certify their production by a seeded NMF solver. Each replicate uses the
same positive-SD genes. The supplied clustering uses the retained normalized spectra, with at
most `R` neighbors and the strict cutoff of Methods. Every cluster median must have positive
mass: only then do all normalized programs sum to one. With these programs fixed, each cell
has a nonnegative least-squares usage; a positive-mass usage gives simplex fractions.
With those fractions fixed, each gene has a TPM refit. `M` indexes all raw genes for the TPM
denominator: fit all genes and restrict afterwards, not before computing library sizes.
Neither fit need be unique. -/
theorem exists_consensus_fit {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype M]
    {R : ℕ} (C : I → M → NNReal) (genes : J ↪ {m // 0 < geneSD (fun i g => (C i g : ℝ)) m})
    {ε : Fin R → ℝ} (runs : (r : Fin R) → Replicate (K := K)
      (fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)) (ε r))
    (L : {n : ℕ // 0 < n ∧ n ≤ R ∧ n < Fintype.card (Fin R × K)}) (τ : ℝ)
    (A : Clustering (stacked fun r => (runs r).spectra)
      (retained (stacked fun r => (runs r).spectra) ⟨L.val, L.property.1, L.property.2.2⟩
        (Set.Iio τ)) K) (hmass : ∀ k, 0 < ∑ j, consensus A k j) :
    let X := fun i j => scaledCounts (fun i g => (C i g : ℝ)) i (genes j)
    (∀ k, ∑ j, programs A k j = 1) ∧ ∃ (U : I → K → ℝ) (G : M → K → ℝ),
      (∀ i, 0 ≤ U i ∧ IsMinOn (residual (programs A) (X i)) (Set.Ici 0) (U i)) ∧
      (∀ i, 0 ≤ fractions (U i) ∧ (0 < ∑ k, U i k → ∑ k, fractions (U i) k = 1)) ∧
      ∀ m, 0 ≤ G m ∧ IsMinOn (residual (fun k i => fractions (U i) k)
        (fun i => tpm (fun i g => (C i g : ℝ)) i m)) (Set.Ici 0) (G m) := by
  intro X
  refine ⟨fun k => sum_fractions (hmass k), ?_⟩
  have hg (k j) : 0 ≤ programs A k j := fractions_nonneg
    (consensus_nonneg A (stacked_nonneg (fun r => (runs r).spectra_nonneg)) k) j
  choose U hU hm using fun i => exists_nnls (programs A) hg (X i)
  have hf (k i) : 0 ≤ fractions (U i) k := fractions_nonneg (hU i) k
  choose G hG hn using fun m => exists_nnls _ hf (fun i => tpm (fun i g => (C i g : ℝ)) i m)
  exact ⟨U, G, fun i => ⟨hU i, hm i⟩, fun i => ⟨fun k => hf k i, sum_fractions⟩,
    fun m => ⟨hG m, hn m⟩⟩

/-- Mean Euclidean distance from a row to the observations indexed by `s`, used for the
within-cluster and between-cluster distances of the silhouette. -/
def meanDistance {P J : Type*} [Fintype J] (X : P → EuclideanSpace ℝ J)
    (p : P) (s : Finset P) : ℝ := (∑ q ∈ s, dist (X p) (X q)) / s.card

/-- Silhouette of a row with assigned label `label p`. Compare its mean Euclidean distance
`a` to *other* members of its own cluster with the least mean distance `b` to an occupied
other cluster. A singleton scores zero; coincident clusters also score zero when `a = b = 0`.
The score for an entire partition is defined only in the range checked by `meanSilhouette`. -/
def rowSilhouette {P J K : Type*} [Fintype P] [Fintype J] (X : P → EuclideanSpace ℝ J)
    (label : P → K) (p : P) : ℝ := by
  classical
  let own := Finset.univ.filter fun q => label q = label p ∧ q ≠ p
  let others := (Finset.univ.image label).erase (label p)
  exact if own.Nonempty then
    if ho : others.Nonempty then
      let a := meanDistance X p own
      let b := others.inf' ho (fun k => meanDistance X p (Finset.univ.filter (label · = k)))
      (b - a) / max a b
    else 0
  else 0

/-- Mean silhouette over observations, not over clusters. As in the silhouette diagnostic,
it is undefined unless there are at least two occupied labels and fewer labels than rows. -/
def meanSilhouette {P J K : Type*} [Fintype P] [Fintype J] (X : P → EuclideanSpace ℝ J)
    (label : P → K) : Option ℝ := by
  classical
  let n := (Finset.univ.image label).card
  exact if 2 ≤ n ∧ n < Fintype.card P then
    some ((∑ p, rowSilhouette X label p) / Fintype.card P) else none

/-- Frobenius reconstruction error of an expression matrix, the square root of its total
squared residual, not the squared residual or an average of errors from replicate runs. -/
def frobeniusError {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (X : I → J → ℝ) (U : I → K → ℝ) (G : K → J → ℝ) : ℝ :=
  Real.sqrt (∑ i, residual G (X i) (U i))

/-- Stability and reconstruction error at one candidate rank, for comparison across ranks.
All replicate rows enter the clustering, without the local-density filter. The first value is
mean silhouette on the L2-normalized stacked spectra. The second is the Frobenius error of
an NNLS fit to the resulting fixed consensus programs. These diagnostics do not choose a rank. -/
def rankDiagnostics {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    {X : I → J → ℝ} {ε : R → ℝ} (runs : (r : R) → Replicate (K := K) X (ε r))
    (A : {A : Clustering (stacked fun r => (runs r).spectra) Finset.univ K //
      ∀ k, 0 < ∑ j, consensus A k j})
    (fit : {U : I → K → ℝ // ∀ i, 0 ≤ U i ∧
      IsMinOn (residual (programs A.val) (X i)) (Set.Ici 0) (U i)}) : Option ℝ × ℝ :=
  (meanSilhouette (stacked fun r => (runs r).spectra)
      (fun p => A.val.label ⟨p, Finset.mem_univ p⟩),
    frobeniusError X fit.val (programs A.val))

end Domains.Biology.Omics.ConsensusNMF
