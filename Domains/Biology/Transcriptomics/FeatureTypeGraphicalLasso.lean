/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GraphicalLasso
public import MathlibExt.Probability.Statistics.PCA
public import CSLibExt.MachineLearning.GraphicalModels.PoissonMarkovNetwork
import Domains.Biology.Omics.CovarianceBridge

/-!
# Feature-type-penalized graphical lasso for transcription and splicing networks

Saha et al. build a *transcriptome-wide network* from RNA-seq data. Each gene `g` contributes its
total expression `TE g = ∑ x k` over its isoforms `k` and the isoform ratios `IR k = x k / TE g`
of its isoforms, the gene's least abundant isoform dropped because the ratios of an expressed
gene sum to one. With `S` the sample covariance of these features after normalization, the
network is the support of

`Θ̂ = argmin_{Θ ≻ 0} -log det Θ + tr (S Θ) + ‖Λ ∘ Θ‖₁`  (Equation (1)),

whose penalty matrix `Λ` (Equation (2)) has `λ_d` on the diagonal, `λ_s` between distinct
features of one gene, and `λ_tt`, `λ_ti` or `λ_ii` between features of distinct genes by whether
both are TE features, one of each type, or both IR features. This is a weighted graphical lasso,
`MathlibExt.Probability.Statistics.GraphicalLasso.IsGraphicalLassoEstimate` with the penalty
matrix `|Λ|`, so its existence, uniqueness and optimality conditions come from that module.

## Main definitions

* `totalExpression`, `isoformRatio`: TE of a gene and IR of an isoform; `IsLeastAbundantChoice`:
  a choice of a least abundant isoform `drop g` of each gene.
* `FeatureType`, `Feature`, `Feature.gene`, `Feature.type`, `featureValue`: the TE features of the
  genes and the IR features of the isoforms that are not dropped, with their genes and types.
* `AssociationType`, `associationType`: the label of an edge by the types of its two features.
* `Penalties`, `penaltyMatrix`: the five penalties and the matrix `Λ` of Equation (2), for any
  features with a gene and a type.
* `objective`, `IsEstimate`: the objective of Equation (1) and its minimizers over positive
  definite matrices. The network of a precision matrix `Θ`, joining `r ≠ c` when `Θ r c ≠ 0`, is
  `Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork.markovGraph Θ`.
* `partialCorr`: the partial correlation `-Θ r c / √(Θ r r Θ c c)` of two features given the
  others.

## Main results

* `sum_isoformRatio`, `isoformRatio_eq_one_sub`, `eq_zero_of_forall_sum_mul_isoformRatio_eq`:
  the isoform ratios of an expressed gene sum to one, so a dropped ratio is determined by the
  others, while the kept ratios satisfy no nontrivial affine relation identically.
* `isEstimate_iff`, `IsEstimate.unique`: Equation (1) is the weighted graphical lasso with penalty
  matrix `|Λ|`, so it has at most one minimizer, for any `S` and any real penalties.
* `existsUnique_isEstimate`: for positive semidefinite `S` with positive diagonal and nonzero
  `λ_s`, `λ_tt`, `λ_ti`, `λ_ii`, the estimate exists and is unique, for any `λ_d` (`λ_d = 0` in the
  source) and even for singular `S`; `existsUnique_isEstimate_of_diag_ne_zero` covers `λ_d ≠ 0`
  and positive semidefinite `S`. `existsUnique_isEstimate_sampleCov`: this applies to the sample
  covariance of `n` samples with no constant feature, which is singular for `n ≤ p` features,
  `0 < p` (`MathlibExt.Biology.Omics.CovarianceBridge.det_sampleCov_eq_zero_of_le`); then the
  unpenalized problem has no minimizer (`not_isEstimate_zero_sampleCov`), as for every singular
  `S` (`not_isEstimate_zero_of_det_eq_zero`).
* `isEstimate_iff_exists_subgradient`: **optimality conditions**: for nonnegative penalties and
  symmetric `S`, a positive definite `Θ` is the estimate iff `Θ⁻¹ - S - Λ ⊙ Γ = 0` with
  `Γ r c = sign Θ r c` where `Θ r c ≠ 0` and `Γ r c ∈ [-1, 1]` where `Θ r c = 0`.
  `IsEstimate.inv_apply_self`: `(Θ⁻¹) r r = S r r + |λ_d|`, so `Θ⁻¹` and `S` share their diagonal
  for `λ_d = 0` (any `S`, any penalties). `IsEstimate.abs_inv_sub_le`,
  `IsEstimate.abs_inv_sub_eq_of_adj`, `IsEstimate.not_adj_of_abs_inv_sub_lt`: for nonnegative
  penalties and symmetric `S`, `|(Θ⁻¹) r c - S r c| ≤ Λ r c`, with equality on every edge, so a
  pair with `|(Θ⁻¹) r c - S r c| < Λ r c` is not an edge.
* `markovGraph_adj_iff_partialCorr_ne_zero`, `abs_partialCorr_lt_one`,
  `partialCorrelation_submatrix_inv`, `condIndepFun_iff_not_adj`: for positive definite `Θ`, the
  edges are the pairs of distinct features with nonzero partial correlation, which lies in
  `(-1, 1)`; it is the partial correlation of the Gaussian model with covariance `Θ⁻¹`, in which
  two features are conditionally independent given the others exactly when they are not joined.

## References

* A. Saha, Y. Kim, A. D. H. Gewirtz et al., *Co-expression networks reveal the tissue-specific
  regulation of transcription and splicing*, Genome Research 27 (2017), 1843–1858,
  Methods, "Preprocessing for per-tissue TWNs" and "Per-tissue Transcriptome-Wide Networks",
  Equations (1)–(2).
* J. Friedman, T. Hastie and R. Tibshirani, *Sparse inverse covariance estimation with the
  graphical lasso*, Biostatistics 9 (2008), 432–441.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.FeatureTypeGraphicalLasso

open Matrix Real Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GraphicalLasso
open MathlibExt.Probability.Statistics.GaussianGraphicalModel
  (gaussLogLik IsSupportedOn partialCorrelation partialCorrelation_eq rest measurable_rest
    condIndepFun_iff_inv_apply_eq_zero)
open MathlibExt.Probability.Statistics.PCA (sampleCov sampleCov_posSemidef sampleCov_apply colMean)
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork (markovGraph markovGraph_adj)

/-! ### Total expression and isoform ratios -/

section Features

variable {G K : Type*} [Fintype K] [DecidableEq G]

/-- **Total expression of a gene.** The total expression of gene `g` is the sum of the abundances
`x k` of its isoforms `k` (those with `geneOf k = g`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Figure 1A. -/
noncomputable def totalExpression (geneOf : K → G) (x : K → ℝ) (g : G) : ℝ :=
  ∑ k with geneOf k = g, x k

/-- **Isoform ratio.** The isoform ratio of isoform `k` is its abundance divided by the total
expression of its gene, `x k / totalExpression geneOf x (geneOf k)`. For an unexpressed gene this is
Lean's `x k / 0 = 0` (the source imputes these undefined ratios).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Preprocessing for
per-tissue TWNs". -/
noncomputable def isoformRatio (geneOf : K → G) (x : K → ℝ) (k : K) : ℝ :=
  x k / totalExpression geneOf x (geneOf k)

/-- **The isoform ratios of an expressed gene sum to one.** This is the linear dependency that
dropping one isoform per gene avoids.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
theorem sum_isoformRatio {geneOf : K → G} {x : K → ℝ} {g : G}
    (hg : totalExpression geneOf x g ≠ 0) :
    ∑ k with geneOf k = g, isoformRatio geneOf x k = 1 := by
  have h : ∑ k with geneOf k = g, isoformRatio geneOf x k =
      ∑ k with geneOf k = g, x k / totalExpression geneOf x g :=
    sum_congr rfl fun k hk => by rw [isoformRatio, (mem_filter.1 hk).2]
  rw [h, ← sum_div]
  exact div_self hg

/-- **A dropped ratio is determined by the others.** For an isoform `k₀` of an expressed gene,
`IR k₀ = 1 - ∑ IR k` over the other isoforms `k` of the same gene.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs" (the least abundant isoform is excluded to avoid this linear
dependency). -/
theorem isoformRatio_eq_one_sub [DecidableEq K] {geneOf : K → G} {x : K → ℝ} {k₀ : K}
    (hg : totalExpression geneOf x (geneOf k₀) ≠ 0) :
    isoformRatio geneOf x k₀ =
      1 - ∑ k with geneOf k = geneOf k₀ ∧ k ≠ k₀, isoformRatio geneOf x k := by
  have hmem : k₀ ∈ ({k | geneOf k = geneOf k₀} : Finset K) := by simp
  have hset : ({k | geneOf k = geneOf k₀ ∧ k ≠ k₀} : Finset K) =
      ({k | geneOf k = geneOf k₀} : Finset K).erase k₀ := by
    ext k
    simp [and_comm]
  rw [hset, eq_sub_iff_add_eq, add_sum_erase _ _ hmem, sum_isoformRatio hg]

/-- **The kept ratios satisfy no nontrivial affine relation.** If `drop g` is an isoform of `g` and
`∑ c k IR k = d`, summed over the other isoforms `k` of `g`, holds for every abundance vector that
expresses `g`, then `d = 0` and `c k = 0` for each such `k`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
theorem eq_zero_of_forall_sum_mul_isoformRatio_eq [DecidableEq K] {geneOf : K → G} {drop : G → K}
    {g : G} (hdrop : geneOf (drop g) = g) (c : K → ℝ) (d : ℝ)
    (h : ∀ x : K → ℝ, totalExpression geneOf x g ≠ 0 →
      ∑ k with geneOf k = g ∧ k ≠ drop g, c k * isoformRatio geneOf x k = d) :
    d = 0 ∧ ∀ k, geneOf k = g → k ≠ drop g → c k = 0 := by
  have hd0 : d = 0 := by
    have hT : totalExpression geneOf (Pi.single (drop g) 1) g = 1 := by
      simp [totalExpression, sum_pi_single', hdrop]
    rw [← h (Pi.single (drop g) 1) (by rw [hT]; exact one_ne_zero)]
    refine sum_eq_zero fun k hk => ?_
    have hk' : k ≠ drop g := (mem_filter.1 hk).2.2
    simp [isoformRatio, hk']
  refine ⟨hd0, fun k₁ hk₁ hne => ?_⟩
  have hT : totalExpression geneOf (Pi.single (drop g) 1 + Pi.single k₁ 1) g = 2 := by
    simp only [totalExpression, Pi.add_apply, sum_add_distrib, sum_pi_single', mem_filter,
      mem_univ, true_and, hdrop, hk₁, ite_true]
    norm_num
  have hIR : isoformRatio geneOf (Pi.single (drop g) 1 + Pi.single k₁ 1) k₁ = 1 / 2 := by
    rw [isoformRatio, hk₁, hT]
    simp [hne]
  have hrel := h (Pi.single (drop g) 1 + Pi.single k₁ 1) (by rw [hT]; norm_num)
  rw [hd0, sum_eq_single k₁ (fun k hk hkk => ?_) (fun hk => ?_), hIR] at hrel
  · linarith
  · have hk' : k ≠ drop g := (mem_filter.1 hk).2.2
    simp [isoformRatio, hk', hkk]
  · exact absurd (mem_filter.2 ⟨mem_univ _, hk₁, hne⟩) hk

/-- **Choice of least abundant isoforms.** `drop` chooses a least abundant isoform of each gene for
the abundances `a`: for every isoform `k`, `drop (geneOf k)` is an isoform of the same gene with
`a (drop (geneOf k)) ≤ a k`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
def IsLeastAbundantChoice (geneOf : K → G) (a : K → ℝ) (drop : G → K) : Prop :=
  ∀ k, geneOf (drop (geneOf k)) = geneOf k ∧ a (drop (geneOf k)) ≤ a k

omit [DecidableEq G] [Fintype K] in
/-- **Least abundant isoforms can be chosen.** With finitely many isoforms, at least one, a least
abundant isoform can be chosen for every gene that has an isoform (any isoform for the others).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
theorem exists_isLeastAbundantChoice [Finite K] [Nonempty K] (geneOf : K → G) (a : K → ℝ) :
    ∃ drop : G → K, IsLeastAbundantChoice geneOf a drop := by
  classical
  have := Fintype.ofFinite K
  have hmin : ∀ g : G, ∃ k₀ : K, (∃ k, geneOf k = g) → geneOf k₀ = g ∧
      ∀ k, geneOf k = g → a k₀ ≤ a k := fun g => by
    by_cases hg : ∃ k, geneOf k = g
    · obtain ⟨k₀, hk₀, hmin⟩ := ({k | geneOf k = g} : Finset K).exists_min_image a
        (by obtain ⟨k, hk⟩ := hg; exact ⟨k, by simp [hk]⟩)
      exact ⟨k₀, fun _ => ⟨by simpa using hk₀, fun k hk => hmin k (by simp [hk])⟩⟩
    · exact ⟨Classical.arbitrary K, fun h => absurd h hg⟩
  choose drop hdrop using hmin
  exact ⟨drop, fun k => ⟨(hdrop _ ⟨k, rfl⟩).1, (hdrop _ ⟨k, rfl⟩).2 k rfl⟩⟩

/-- **Feature types.** A network feature is a total expression (`te`) or an isoform ratio (`ir`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2) (`type(k)`). -/
inductive FeatureType
  /-- Total expression of a gene. -/
  | te
  /-- Isoform ratio of an isoform. -/
  | ir
  deriving DecidableEq

/-- **Network features.** For isoforms with genes `geneOf` and dropped isoforms `drop`, the features
are the total expression of each gene `g` (`Sum.inl g`) and the isoform ratio of each isoform `k`
other than `drop (geneOf k)` (`Sum.inr`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
abbrev Feature (geneOf : K → G) (drop : G → K) : Type _ :=
  G ⊕ {k : K // k ≠ drop (geneOf k)}

variable {geneOf : K → G} {drop : G → K}

/-- **Gene of a feature.** The gene of the total expression of `g` is `g`; the gene of the isoform
ratio of `k` is `geneOf k`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2) (`gene(k)`). -/
def Feature.gene : Feature geneOf drop → G
  | .inl g => g
  | .inr k => geneOf k.1

/-- **Type of a feature.** A total expression has type `te` and an isoform ratio type `ir`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2) (`type(k)`). -/
def Feature.type : Feature geneOf drop → FeatureType
  | .inl _ => .te
  | .inr _ => .ir

/-- **Association types.** The label of a network edge by the types of its two features:
`transcription` for co-regulated transcription, `expressionSplicing` for an association between a
gene's total expression and another gene's splicing, and `splicing` for co-regulated splicing. The
labels name statistical associations, not causal relations.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Figure 1C. -/
inductive AssociationType
  /-- An edge between two total-expression features. -/
  | transcription
  /-- An edge between a total-expression feature and an isoform-ratio feature. -/
  | expressionSplicing
  /-- An edge between two isoform-ratio features. -/
  | splicing
  deriving DecidableEq

/-- **Association type of a pair of feature types.** Two `te` types give `transcription`, a `te`
and an `ir` type, in either order, give `expressionSplicing`, and two `ir` types give `splicing`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues" (TE-TE, TE-IR and IR-IR
edges). -/
def associationType : FeatureType → FeatureType → AssociationType
  | .te, .te => .transcription
  | .te, .ir => .expressionSplicing
  | .ir, .te => .expressionSplicing
  | .ir, .ir => .splicing

/-- **Feature values.** For the abundances `x`, a total-expression feature takes the value
`totalExpression` and an isoform-ratio feature the value `isoformRatio` (before the normalization of
the source).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Preprocessing for
per-tissue TWNs". -/
noncomputable def featureValue (x : K → ℝ) : Feature geneOf drop → ℝ
  | .inl g => totalExpression geneOf x g
  | .inr k => isoformRatio geneOf x k.1

/-- **Abundances from total expression and ratios.** For an expressed gene, `x k = IR k · TE`; with
`isoformRatio_eq_one_sub`, a gene's total expression and kept ratios determine the abundances of all
its isoforms.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues". -/
theorem eq_mul_totalExpression {x : K → ℝ} {k : K}
    (hg : totalExpression geneOf x (geneOf k) ≠ 0) :
    x k = isoformRatio geneOf x k * totalExpression geneOf x (geneOf k) := by
  rw [isoformRatio, div_mul_cancel₀ _ hg]

end Features

/-! ### The feature-type penalty matrix -/

/-- **The five penalties of the feature-type penalty matrix.** `diag` (`λ_d`) is on the diagonal,
`same` (`λ_s`) between distinct features of one gene, and `teTE` (`λ_tt`), `teIR` (`λ_ti`) and
`irIR` (`λ_ii`) between features of distinct genes that are both TE features, of different types, or
both IR features.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
structure Penalties where
  /-- `λ_d`, on the diagonal. -/
  diag : ℝ
  /-- `λ_s`, between distinct features of the same gene. -/
  same : ℝ
  /-- `λ_tt`, between TE features of distinct genes. -/
  teTE : ℝ
  /-- `λ_ti`, between a TE feature and an IR feature of distinct genes. -/
  teIR : ℝ
  /-- `λ_ii`, between IR features of distinct genes. -/
  irIR : ℝ

namespace Penalties

/-- **Penalty between features of distinct genes.** For types `a` and `b`, it is `λ_tt` for two TE
features, `λ_ii` for two IR features and `λ_ti` for one of each.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def cross (pen : Penalties) : FeatureType → FeatureType → ℝ
  | .te, .te => pen.teTE
  | .te, .ir => pen.teIR
  | .ir, .te => pen.teIR
  | .ir, .ir => pen.irIR

/-- **Nonnegative penalties.** All five penalties are nonnegative, as in the source (`λ_d = 0`,
`λ_s = 0.05`, and `λ_tt`, `λ_ti = λ_ii` between `0.25` and `0.5`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks". -/
def Nonneg (pen : Penalties) : Prop :=
  0 ≤ pen.diag ∧ 0 ≤ pen.same ∧ 0 ≤ pen.teTE ∧ 0 ≤ pen.teIR ∧ 0 ≤ pen.irIR

/-- **Absolute values of the penalties.** Each of the five penalties replaced by its absolute value.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equations (1)–(2) (`‖Λ ∘ Θ‖₁` sees only `|Λ|`). -/
def abs (pen : Penalties) : Penalties :=
  ⟨|pen.diag|, |pen.same|, |pen.teTE|, |pen.teIR|, |pen.irIR|⟩

/-- **The cross-gene penalty is symmetric in the types.**

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem cross_comm (pen : Penalties) (a b : FeatureType) : pen.cross a b = pen.cross b a := by
  cases a <;> cases b <;> rfl

/-- **Absolute value of a cross-gene penalty.** `|cross a b|` is the cross-gene penalty of the
absolute penalties.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem abs_cross (pen : Penalties) (a b : FeatureType) : |pen.cross a b| = pen.abs.cross a b := by
  cases a <;> cases b <;> rfl

/-- **Nonnegative cross-gene penalties.** For nonnegative penalties every cross-gene penalty is
nonnegative.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem cross_nonneg {pen : Penalties} (h : pen.Nonneg) (a b : FeatureType) :
    0 ≤ pen.cross a b := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := h
  cases a <;> cases b <;> assumption

/-- **Nonzero cross-gene penalties.** If `λ_tt`, `λ_ti` and `λ_ii` are nonzero, so is every
cross-gene penalty.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem cross_ne_zero {pen : Penalties} (htt : pen.teTE ≠ 0) (hti : pen.teIR ≠ 0)
    (hii : pen.irIR ≠ 0) (a b : FeatureType) : pen.cross a b ≠ 0 := by
  cases a <;> cases b <;> assumption

/-- **Absolute penalties are nonnegative.**

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks". -/
theorem abs_nonneg (pen : Penalties) : pen.abs.Nonneg :=
  ⟨_root_.abs_nonneg _, _root_.abs_nonneg _, _root_.abs_nonneg _, _root_.abs_nonneg _,
    _root_.abs_nonneg _⟩

/-- **Nonnegative penalties are their own absolute values.**

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks". -/
theorem abs_eq_self {pen : Penalties} (h : pen.Nonneg) : pen.abs = pen := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  simp only [abs, abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg h₃, abs_of_nonneg h₄,
    abs_of_nonneg h₅]

end Penalties

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G]

/-- **The feature-type penalty matrix.** For features `r` with genes `gene r` and types `type r`,
`Λ r c` is `λ_d` if `r = c`, `λ_s` if `r ≠ c` and `gene r = gene c`, and otherwise `λ_tt`, `λ_ti` or
`λ_ii` by whether `type r` and `type c` are both TE, one of each, or both IR (`Penalties.cross`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def penaltyMatrix (gene : ι → G) (type : ι → FeatureType) (pen : Penalties) : Matrix ι ι ℝ :=
  of fun r c => if r = c then pen.diag else if gene r = gene c then pen.same
    else pen.cross (type r) (type c)

variable {gene : ι → G} {type : ι → FeatureType} {pen : Penalties}

/-- **Diagonal penalty.** `Λ r r = λ_d`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
@[simp]
theorem penaltyMatrix_apply_self (r : ι) : penaltyMatrix gene type pen r r = pen.diag := by
  simp [penaltyMatrix]

/-- **Same-gene penalty.** Distinct features of one gene have penalty `λ_s`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_apply_of_ne_of_gene_eq {r c : ι} (hrc : r ≠ c) (hg : gene r = gene c) :
    penaltyMatrix gene type pen r c = pen.same := by
  simp [penaltyMatrix, hrc, hg]

/-- **Cross-gene penalty by feature types.** Features of distinct genes have penalty
`Penalties.cross (type r) (type c)`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_apply_of_gene_ne {r c : ι} (hg : gene r ≠ gene c) :
    penaltyMatrix gene type pen r c = pen.cross (type r) (type c) := by
  have hrc : r ≠ c := fun h => hg (h ▸ rfl)
  simp [penaltyMatrix, hrc, hg]

/-- **The penalty matrix is symmetric.**

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_isSymm : (penaltyMatrix gene type pen).IsSymm := by
  refine IsSymm.ext fun r c => ?_
  simp only [penaltyMatrix, of_apply, eq_comm (a := c), eq_comm (a := gene c), pen.cross_comm]

/-- **Nonnegative penalty matrix.** For nonnegative penalties every entry of `Λ` is nonnegative.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_nonneg (h : pen.Nonneg) (r c : ι) : 0 ≤ penaltyMatrix gene type pen r c := by
  simp only [penaltyMatrix, of_apply]
  split_ifs
  exacts [h.1, h.2.1, Penalties.cross_nonneg h _ _]

/-- **Absolute value of the penalty matrix.** `|Λ r c|` is the entry of the penalty matrix of the
absolute penalties.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem abs_penaltyMatrix (r c : ι) :
    |penaltyMatrix gene type pen r c| = penaltyMatrix gene type pen.abs r c := by
  simp only [penaltyMatrix, of_apply]
  split_ifs
  exacts [rfl, rfl, pen.abs_cross _ _]

/-- **Nonzero off-diagonal penalties.** If `λ_s`, `λ_tt`, `λ_ti` and `λ_ii` are nonzero, every
off-diagonal entry of `Λ` is nonzero.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_ne_zero (hs : pen.same ≠ 0) (htt : pen.teTE ≠ 0) (hti : pen.teIR ≠ 0)
    (hii : pen.irIR ≠ 0) {r c : ι} (hrc : r ≠ c) : penaltyMatrix gene type pen r c ≠ 0 := by
  simp only [penaltyMatrix, of_apply, hrc, ↓reduceIte]
  split_ifs
  exacts [hs, Penalties.cross_ne_zero htt hti hii _ _]

/-! ### The estimate -/

variable [Fintype ι]

/-- **The objective of Equation (1).** `-log det Θ + tr (S Θ) + ‖Λ ∘ Θ‖₁`, where `Λ ∘ Θ` is the
entrywise product (`Λ ⊙ Θ`) and `‖·‖₁` the entrywise `ℓ¹` norm.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
noncomputable def objective (S Λ Θ : Matrix ι ι ℝ) : ℝ :=
  -log Θ.det + (S * Θ).trace + ∑ r, ∑ c, |(Λ ⊙ Θ) r c|

/-- **The feature-type-penalized precision estimate.** `Θ` is positive definite and minimizes
`objective S Λ` over positive definite matrices.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
def IsEstimate (S Λ Θ : Matrix ι ι ℝ) : Prop :=
  Θ.PosDef ∧ ∀ Θ' : Matrix ι ι ℝ, Θ'.PosDef → objective S Λ Θ ≤ objective S Λ Θ'

/-- **The objective through the Gaussian log-likelihood.**
`objective S Λ Θ = -(log det Θ - tr (S Θ) - ∑ |Λ r c| |Θ r c|)`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1); J. Friedman, T. Hastie and R. Tibshirani,
"Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441,
Section 2. -/
theorem objective_eq (S Λ Θ : Matrix ι ι ℝ) :
    objective S Λ Θ = -(gaussLogLik S Θ - ∑ r, ∑ c, |Λ r c| * |Θ r c|) := by
  simp only [objective, gaussLogLik, hadamard_apply, abs_mul]
  ring

/-- **Equation (1) is a weighted graphical lasso.** `Θ` minimizes `-log det Θ + tr (S Θ) + ‖Λ ∘ Θ‖₁`
iff it maximizes `log det Θ - tr (S Θ) - ∑ |Λ r c| |Θ r c|`, the graphical lasso with penalty matrix
`|Λ|`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1); J. Friedman, T. Hastie and R. Tibshirani,
"Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441,
Section 2. -/
theorem isEstimate_iff {S Λ Θ : Matrix ι ι ℝ} :
    IsEstimate S Λ Θ ↔ IsGraphicalLassoEstimate (of fun r c => |Λ r c|) S Θ := by
  simp only [IsEstimate, IsGraphicalLassoEstimate, objective_eq, of_apply, neg_le_neg_iff]

/-- **Uniqueness of the estimate.** Equation (1) has at most one minimizer, for any `S` and any real
penalty matrix, as the objective is strictly convex on positive definite matrices.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
theorem IsEstimate.unique {S Λ Θ₁ Θ₂ : Matrix ι ι ℝ} (h₁ : IsEstimate S Λ Θ₁)
    (h₂ : IsEstimate S Λ Θ₂) : Θ₁ = Θ₂ :=
  (isEstimate_iff.1 h₁).unique (fun _ _ => _root_.abs_nonneg _) (isEstimate_iff.1 h₂)

omit [Fintype ι] in
/-- **The entrywise absolute penalty matrix.** `|Λ|` is the penalty matrix of the absolute
penalties.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem of_abs_penaltyMatrix :
    (of fun r c => |penaltyMatrix gene type pen r c|) = penaltyMatrix gene type pen.abs := by
  ext r c
  exact abs_penaltyMatrix r c

/-- **Existence and uniqueness, unpenalized diagonal allowed.** For a positive semidefinite `S` with
positive diagonal and nonzero `λ_s`, `λ_tt`, `λ_ti` and `λ_ii`, Equation (1) has exactly one
minimizer, whatever `λ_d` (the source takes `λ_d = 0`) and even when `S` is singular.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks" (`λ_d = 0`, `λ_s = 0.05`). -/
theorem existsUnique_isEstimate (hs : pen.same ≠ 0) (htt : pen.teTE ≠ 0) (hti : pen.teIR ≠ 0)
    (hii : pen.irIR ≠ 0) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hSd : ∀ r, 0 < S r r) :
    ∃! Θ, IsEstimate S (penaltyMatrix gene type pen) Θ := by
  refine (existsUnique_congr fun Θ => isEstimate_iff).2 ?_
  exact existsUnique_isGraphicalLassoEstimate_of_offDiag_pos (fun _ _ => _root_.abs_nonneg _)
    (fun r c hrc => abs_pos.2 (penaltyMatrix_ne_zero hs htt hti hii hrc)) hS hSd

/-- **Existence and uniqueness with a penalized diagonal.** For a positive semidefinite `S` and
`λ_d ≠ 0`, Equation (1) has exactly one minimizer, whatever the other penalties.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
theorem existsUnique_isEstimate_of_diag_ne_zero (hd : pen.diag ≠ 0) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : ∃! Θ, IsEstimate S (penaltyMatrix gene type pen) Θ := by
  refine (existsUnique_congr fun Θ => isEstimate_iff).2 ?_
  exact existsUnique_isGraphicalLassoEstimate (fun _ _ => _root_.abs_nonneg _)
    (fun r => by simpa using abs_pos.2 hd) hS

/-- **Without penalties a singular `S` has no estimate.** If `det S = 0`, no positive definite `Θ`
minimizes `-log det Θ + tr (S Θ)`. For `S v = 0` with `v ≠ 0`, the positive definite `Θ + v vᵀ` has
the same trace term and the larger determinant `det Θ · (1 + vᵀ Θ⁻¹ v)`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Data from the GTEx
project" (6000 TE and 9000 IR features per tissue from at most 449 individuals, so fewer samples
than features). -/
theorem not_isEstimate_zero_of_det_eq_zero {S : Matrix ι ι ℝ} (hS : S.det = 0)
    (Θ : Matrix ι ι ℝ) : ¬ IsEstimate S 0 Θ := by
  rintro ⟨hΘ, hmin⟩
  obtain ⟨v, hv0, hSv⟩ := exists_mulVec_eq_zero_iff.2 hS
  have hu : IsUnit Θ.det := isUnit_iff_ne_zero.2 hΘ.det_pos.ne'
  have hvv : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have hΘ' : (Θ + vecMulVec v v).PosDef := hΘ.add_posSemidef hvv
  have hq : 0 < v ⬝ᵥ Θ⁻¹ *ᵥ v := by simpa using hΘ.inv.dotProduct_mulVec_pos hv0
  have hfac : Θ + vecMulVec v v =
      Θ * (1 + replicateCol Unit (Θ⁻¹ *ᵥ v) * replicateRow Unit v) := by
    rw [Matrix.mul_add, Matrix.mul_one, replicateCol_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, vecMulVec_eq Unit]
  have hdet : (Θ + vecMulVec v v).det = Θ.det * (1 + v ⬝ᵥ Θ⁻¹ *ᵥ v) := by
    rw [hfac, det_mul, det_one_add_replicateCol_mul_replicateRow]
  have htr : (S * vecMulVec v v).trace = 0 := by
    rw [mul_vecMulVec, hSv, zero_vecMulVec, trace_zero]
  have h := hmin _ hΘ'
  simp only [objective, zero_hadamard, Matrix.zero_apply, _root_.abs_zero, sum_const_zero,
    add_zero, Matrix.mul_add, trace_add, htr, hdet] at h
  rw [log_mul hΘ.det_pos.ne' (by linarith)] at h
  have := log_pos (by linarith : (1 : ℝ) < 1 + v ⬝ᵥ Θ⁻¹ *ᵥ v)
  linarith

/-- **Existence for sample covariances.** For `n` samples (rows of `X`) of features `Fin p` with
genes and types, none of them constant across the samples, and nonzero `λ_s`, `λ_tt`, `λ_ti` and
`λ_ii`, Equation (1) with `S` the sample covariance has exactly one minimizer, whatever `λ_d`. For
`n ≤ p` this `S` is singular, and then the unpenalized problem has no minimizer
(`not_isEstimate_zero_sampleCov`).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1), and Results, "Reconstructing
Transcriptome-Wide Networks across human tissues". -/
theorem existsUnique_isEstimate_sampleCov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ j, ∃ i i', X i j ≠ X i' j) {gene : Fin p → G} {type : Fin p → FeatureType}
    (hs : pen.same ≠ 0) (htt : pen.teTE ≠ 0) (hti : pen.teIR ≠ 0) (hii : pen.irIR ≠ 0) :
    ∃! Θ, IsEstimate (sampleCov X)
      (penaltyMatrix gene type pen) Θ := by
  refine existsUnique_isEstimate hs htt hti hii (sampleCov_posSemidef X) fun j => ?_
  obtain ⟨i, i', hii'⟩ := hX j
  have hn : (1 : ℝ) < n := by
    have : 2 ≤ n := by
      by_contra h
      have : n ≤ 1 := by omega
      exact hii' (congrArg (X · j) (Fin.ext (by omega)))
    exact_mod_cast this
  rw [sampleCov_apply]
  refine mul_pos (inv_pos.2 (by linarith)) ?_
  have hsq : ∀ k, 0 ≤ (X k j - colMean X j) * (X k j - colMean X j) := fun k => mul_self_nonneg _
  rcases eq_or_ne (X i j) (colMean X j) with h | h
  · have h' : X i' j ≠ colMean X j := fun h' => hii' (h.trans h'.symm)
    exact lt_of_lt_of_le (mul_self_pos.2 (sub_ne_zero.2 h'))
      (single_le_sum (fun k _ => hsq k) (mem_univ i'))
  · exact lt_of_lt_of_le (mul_self_pos.2 (sub_ne_zero.2 h))
      (single_le_sum (fun k _ => hsq k) (mem_univ i))

/-- **No unpenalized estimate for fewer samples than features.** With `n ≤ p` samples of `p > 0`
features, the sample covariance admits no unpenalized minimizer of Equation (1).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Data from the GTEx
project" (6000 TE and 9000 IR features per tissue from at most 449 individuals). -/
theorem not_isEstimate_zero_sampleCov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hnp : n ≤ p)
    (hp : 0 < p) (Θ : Matrix (Fin p) (Fin p) ℝ) :
    ¬ IsEstimate (sampleCov X) 0 Θ :=
  not_isEstimate_zero_of_det_eq_zero
    (MathlibExt.Biology.Omics.CovarianceBridge.det_sampleCov_eq_zero_of_le X hnp hp) Θ

/-! ### Optimality conditions and the network -/

/-- **Optimality conditions.** For nonnegative penalties, a symmetric `S` and a positive definite
`Θ`, `Θ` minimizes Equation (1) iff `Θ⁻¹ - S - Λ ⊙ Γ = 0` for some `Γ` with `Γ r c = sign Θ r c`
where `Θ r c ≠ 0` and `Γ r c ∈ [-1, 1]` where `Θ r c = 0`.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 2 (the sub-gradient equation, with the
penalty matrix `Λ` of A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the
tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858,
Equation (2)). -/
theorem isEstimate_iff_exists_subgradient (hpen : pen.Nonneg) {S Θ : Matrix ι ι ℝ}
    (hS : S.IsSymm) (hΘ : Θ.PosDef) :
    IsEstimate S (penaltyMatrix gene type pen) Θ ↔ ∃ Γ : Matrix ι ι ℝ,
      (∀ r c, Θ r c ≠ 0 → Γ r c = Real.sign (Θ r c)) ∧
      (∀ r c, Θ r c = 0 → Γ r c ∈ Set.Icc (-1) 1) ∧
      Θ⁻¹ - S - penaltyMatrix gene type pen ⊙ Γ = 0 := by
  rw [isEstimate_iff, of_abs_penaltyMatrix, pen.abs_eq_self hpen]
  exact isGraphicalLassoEstimate_iff (penaltyMatrix_nonneg hpen) penaltyMatrix_isSymm hS hΘ

/-- **The diagonal of the covariance estimate.** At the estimate, `(Θ⁻¹) r r = S r r + |λ_d|` for
every feature, for any `S` and any penalties.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 2. -/
theorem IsEstimate.inv_apply_self {S Θ : Matrix ι ι ℝ}
    (h : IsEstimate S (penaltyMatrix gene type pen) Θ) (r : ι) :
    Θ⁻¹ r r = S r r + |pen.diag| := by
  simpa using (isEstimate_iff.1 h).inv_apply_self r

/-- **An unpenalized diagonal keeps the variances.** With `λ_d = 0`, as in the source,
`(Θ⁻¹) r r = S r r`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks" (`λ_d = 0`); J. Friedman, T. Hastie and R. Tibshirani,
"Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441,
Section 2. -/
theorem IsEstimate.inv_apply_self_of_diag_eq_zero (hd : pen.diag = 0) {S Θ : Matrix ι ι ℝ}
    (h : IsEstimate S (penaltyMatrix gene type pen) Θ) (r : ι) : Θ⁻¹ r r = S r r := by
  simpa [hd] using h.inv_apply_self r

omit [DecidableEq ι] [Fintype ι] in
/-- **A precision matrix vanishes off its network.** `Θ r c = 0` for distinct `r, c` that are not
joined in `markovGraph Θ`, the network joining `r ≠ c` when `Θ r c ≠ 0`: the support condition
(`IsSupportedOn`) of Dempster's covariance selection model on that graph.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", and Figure 1B. -/
theorem isSupportedOn_markovGraph (Θ : Matrix ι ι ℝ) : IsSupportedOn (markovGraph Θ) Θ :=
  fun r c hrc hadj => by
    by_contra h
    exact hadj ((SimpleGraph.fromRel_adj _ r c).2 ⟨hrc, Or.inl h⟩)

/-- **Entrywise bound at the estimate.** For nonnegative penalties and a symmetric `S`, the estimate
satisfies `|(Θ⁻¹) r c - S r c| ≤ Λ r c` for all features `r, c`.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 2 (the sub-gradient equation). -/
theorem IsEstimate.abs_inv_sub_le (hpen : pen.Nonneg) {S Θ : Matrix ι ι ℝ} (hS : S.IsSymm)
    (h : IsEstimate S (penaltyMatrix gene type pen) Θ) (r c : ι) :
    |Θ⁻¹ r c - S r c| ≤ penaltyMatrix gene type pen r c := by
  have hP0 := penaltyMatrix_nonneg (gene := gene) (type := type) hpen
  obtain ⟨Γ, hsign, hbox, hkkt⟩ := (isEstimate_iff_exists_subgradient hpen hS h.1).1 h
  have hrc := congrFun (congrFun hkkt r) c
  simp only [Matrix.sub_apply, hadamard_apply, Matrix.zero_apply] at hrc
  have hΓ : |Γ r c| ≤ 1 := by
    by_cases h0 : Θ r c = 0
    · exact abs_le.2 (hbox r c h0)
    · rw [hsign r c h0]
      rcases lt_or_gt_of_ne h0 with h' | h'
      · simp [Real.sign_of_neg h']
      · simp [Real.sign_of_pos h']
  rw [show Θ⁻¹ r c - S r c = penaltyMatrix gene type pen r c * Γ r c by linarith, abs_mul,
    abs_of_nonneg (hP0 r c)]
  exact mul_le_of_le_one_right (hP0 r c) hΓ

/-- **Edges sit on the boundary.** For nonnegative penalties and a symmetric `S`, every edge `r c`
of the estimate's network `markovGraph Θ` has `|(Θ⁻¹) r c - S r c| = Λ r c`, the penalty of its
class.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 2 (the sub-gradient equation). -/
theorem IsEstimate.abs_inv_sub_eq_of_adj (hpen : pen.Nonneg) {S Θ : Matrix ι ι ℝ}
    (hS : S.IsSymm) (h : IsEstimate S (penaltyMatrix gene type pen) Θ) {r c : ι}
    (hadj : (markovGraph Θ).Adj r c) :
    |Θ⁻¹ r c - S r c| = penaltyMatrix gene type pen r c := by
  have h0 : Θ r c ≠ 0 := ((markovGraph_adj h.1.1.isSymm).1 hadj).2
  obtain ⟨Γ, hsign, -, hkkt⟩ := (isEstimate_iff_exists_subgradient hpen hS h.1).1 h
  have hrc := congrFun (congrFun hkkt r) c
  simp only [Matrix.sub_apply, hadamard_apply, Matrix.zero_apply] at hrc
  rw [show Θ⁻¹ r c - S r c = penaltyMatrix gene type pen r c * Γ r c by linarith, abs_mul,
    abs_of_nonneg (penaltyMatrix_nonneg hpen r c), hsign r c h0]
  rcases lt_or_gt_of_ne h0 with h' | h'
  · simp [Real.sign_of_neg h']
  · simp [Real.sign_of_pos h']

/-- **Screening.** For nonnegative penalties and a symmetric `S`, features with
`|(Θ⁻¹) r c - S r c| < Λ r c` are not joined in the estimate's network `markovGraph Θ`.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 2 (the sub-gradient equation). -/
theorem IsEstimate.not_adj_of_abs_inv_sub_lt (hpen : pen.Nonneg) {S Θ : Matrix ι ι ℝ}
    (hS : S.IsSymm) (h : IsEstimate S (penaltyMatrix gene type pen) Θ) {r c : ι}
    (hlt : |Θ⁻¹ r c - S r c| < penaltyMatrix gene type pen r c) : ¬ (markovGraph Θ).Adj r c :=
  fun hadj => hlt.ne (h.abs_inv_sub_eq_of_adj hpen hS hadj)

/-! ### Partial correlations and conditional independence -/

/-- **Partial correlation from the precision matrix.** The partial correlation of features `r` and
`c` given all the others is `-Θ r c / √(Θ r r Θ c c)` (`partialCorrelation_submatrix_inv` relates it
to the conditional covariance).

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues". -/
noncomputable def partialCorr (Θ : Matrix ι ι ℝ) (r c : ι) : ℝ :=
  -Θ r c / √(Θ r r * Θ c c)

omit [DecidableEq ι] [Fintype ι] in
/-- **Vanishing partial correlations.** For a positive definite `Θ`, the partial correlation of `r`
and `c` vanishes iff `Θ r c = 0`.

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 1. -/
theorem partialCorr_eq_zero_iff {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) {r c : ι} :
    partialCorr Θ r c = 0 ↔ Θ r c = 0 := by
  have hpos : 0 < √(Θ r r * Θ c c) := sqrt_pos.2 (mul_pos hΘ.diag_pos hΘ.diag_pos)
  rw [partialCorr, div_eq_zero_iff, neg_eq_zero, or_iff_left hpos.ne']

omit [DecidableEq ι] [Fintype ι] in
/-- **Edges are nonzero partial correlations.** For a positive definite `Θ`, features `r ≠ c` are
joined in `markovGraph Θ` iff their partial correlation given all the other features is nonzero.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues"; J. Friedman, T. Hastie and R.
Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008),
432–441, Section 1. -/
theorem markovGraph_adj_iff_partialCorr_ne_zero {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) {r c : ι} :
    (markovGraph Θ).Adj r c ↔ r ≠ c ∧ partialCorr Θ r c ≠ 0 := by
  rw [markovGraph_adj hΘ.1.isSymm]
  simp only [ne_eq, partialCorr_eq_zero_iff hΘ]

omit [DecidableEq ι] [Fintype ι] in
/-- **Partial correlations lie in `(-1, 1)`.** For a positive definite `Θ` and `r ≠ c`,
`Θ r c ^ 2 < Θ r r Θ c c`, the positive determinant of the `2 × 2` principal submatrix.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues". -/
theorem abs_partialCorr_lt_one {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) {r c : ι} (hrc : r ≠ c) :
    |partialCorr Θ r c| < 1 := by
  have hsym : Θ c r = Θ r c := hΘ.1.isSymm.apply r c
  have hrr := hΘ.diag_pos (i := r)
  have hcc := hΘ.diag_pos (i := c)
  have h2 : (Θ.submatrix ![r, c] ![r, c]).PosDef := hΘ.submatrix fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hdet := h2.det_pos
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hdet
  have hpos : 0 < √(Θ r r * Θ c c) := sqrt_pos.2 (mul_pos hrr hcc)
  rw [partialCorr, abs_div, abs_neg, abs_of_pos hpos, div_lt_one hpos,
    lt_sqrt (_root_.abs_nonneg _), sq_abs]
  nlinarith

/-- **Partial correlation in the Gaussian model with precision `Θ`.** Listing the features as
`Fin 2 ⊕ κ` by `e`, the partial correlation of the first two given the rest, computed from the
conditional covariance of the covariance `Θ⁻¹`
(`MathlibExt.Probability.Statistics.GaussianGraphicalModel.partialCorrelation`), is
`partialCorr Θ (e (inl 0)) (e (inl 1))`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues". -/
theorem partialCorrelation_submatrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (e : Fin 2 ⊕ κ ≃ ι) :
    partialCorrelation (Θ⁻¹.submatrix e e) = partialCorr Θ (e (.inl 0)) (e (.inl 1)) := by
  have hu : IsUnit Θ.det := isUnit_iff_ne_zero.2 hΘ.det_pos.ne'
  rw [partialCorrelation_eq (hΘ.inv.submatrix e.injective), inv_submatrix_equiv,
    nonsing_inv_nonsing_inv _ hu]
  rfl

/-- **Conditional independence in the Gaussian model.** If `V = (X₀, X₁, Y)` is Gaussian with
covariance `Θ⁻¹` for a positive definite `Θ`, its coordinates listed as `Fin 2 ⊕ κ` by `e`, then
`X₀` and `X₁` are conditionally independent given `Y` iff the features `e (inl 0)` and `e (inl 1)`
are not joined in the network `markovGraph Θ` (the pairwise Markov property,
`MathlibExt.Probability.Statistics.GaussianGraphicalModel.condIndepFun_iff_inv_apply_eq_zero`).

Source: J. Friedman, T. Hastie and R. Tibshirani, "Sparse inverse covariance estimation with the
graphical lasso", Biostatistics 9 (2008), 432–441, Section 1; A. Saha, Y. Kim, A. D. H. Gewirtz et
al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing",
Genome Research 27 (2017), 1843–1858, Figure 1B. -/
theorem condIndepFun_iff_not_adj {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → EuclideanSpace ℝ (Fin 2 ⊕ κ)} (hV : Measurable V) {μ : EuclideanSpace ℝ (Fin 2 ⊕ κ)}
    {Θ : Matrix ι ι ℝ} (hΘ : Θ.PosDef) (e : Fin 2 ⊕ κ ≃ ι)
    (hlaw : P.map V = multivariateGaussian μ (Θ⁻¹.submatrix e e)) :
    ((fun ω => V ω (.inl 0)) ⟂ᵢ[fun ω => rest (V ω), measurable_rest.comp hV; P]
      (fun ω => V ω (.inl 1))) ↔ ¬ (markovGraph Θ).Adj (e (.inl 0)) (e (.inl 1)) := by
  have hu : IsUnit Θ.det := isUnit_iff_ne_zero.2 hΘ.det_pos.ne'
  have hne : e (.inl 0) ≠ e (.inl 1) := fun h => by simpa using e.injective h
  rw [condIndepFun_iff_inv_apply_eq_zero hV (hΘ.inv.submatrix e.injective) hlaw,
    inv_submatrix_equiv, nonsing_inv_nonsing_inv _ hu, submatrix_apply,
    markovGraph_adj hΘ.1.isSymm]
  tauto

end Domains.Biology.Transcriptomics.FeatureTypeGraphicalLasso
