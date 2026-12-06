/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.FeatureTypeGraphicalLasso

/-!
# Tests for the feature-type-penalized graphical lasso

Isoforms `0, …, 4` belong to genes `0, 0, 0, 1, 1` (gene `2` has none) with abundances
`2, 3, 7, 5, 11`, so the total expressions are `12`, `16` and `0` and the isoform ratios `1/6`,
`1/4`, `7/12`, `5/16` and `11/16`; `drop = (0, 3, 4)` chooses the least abundant isoforms `0` and
`3`, and the features are the three total expressions and the ratios of isoforms `1`, `2`, `4`.
The penalty tests use five distinct penalties `λ_d = 11`, `λ_s = 2`, `λ_tt = 3`, `λ_ti = 5`,
`λ_ii = 7` on features of genes `0, 0, 1, 1, 2` and types `TE, IR, TE, IR, IR`, which meet every
case of Equation (2), `IR`–`TE` after `TE`–`IR` included. The objective is evaluated at a
determinant-`2` matrix with a penalty matrix that has a negative entry, and the estimates are
checked from the definitions and the base optimality conditions: for `S = [[2, 1], [1, 3]]` and
features of distinct genes and types with `λ_d = 0`, `λ_ti = 2` gives the diagonal estimate
`diag (1/2, 1/3)` (no edge) and `λ_ti = 1/2` the estimate `[[12, -2], [-2, 8]] / 23` (one edge).
The `1 × 1` tests with `S = 2` and no penalty check that an estimate is positive definite (the
zero matrix has the smaller objective `0`) and minimal among positive definite matrices only
(`1/2` is the estimate). One network test uses an asymmetric matrix, the partial-correlation test
an asymmetric matrix whose entry `Θ₁₀` is not read, and the last examples apply the library's
theorems to the fixtures.
-/

@[expose] public section

namespace DomainsTest.Biology.Transcriptomics.FeatureTypeGraphicalLasso

open Matrix Real Finset
open Domains.Biology.Transcriptomics.FeatureTypeGraphicalLasso
open MathlibExt.Probability.Statistics.GraphicalLasso
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork (markovGraph)

/-! ### Total expression, isoform ratios and features -/

/-- **Genes of five isoforms.** Isoforms `0, 1, 2` belong to gene `0` and isoforms `3, 4` to gene
`1`; gene `2` has none.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
def geneOf : Fin 5 → Fin 3 := ![0, 0, 0, 1, 1]

/-- **Abundances of five isoforms.** The abundances `2, 3, 7, 5, 11`, with total expressions `12`,
`16` and `0`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results,
"Reconstructing Transcriptome-Wide Networks across human tissues", and Figure 1A. -/
def x : Fin 5 → ℝ := ![2, 3, 7, 5, 11]

/-- **Dropped isoforms.** Isoforms `0` and `3` are the least abundant isoforms of genes `0` and `1`;
gene `2` gets isoform `4`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Preprocessing for per-tissue TWNs". -/
def drop : Fin 3 → Fin 5 := ![0, 3, 4]

example : totalExpression geneOf x 0 = 12 := by
  rw [totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

example : totalExpression geneOf x 1 = 16 := by
  rw [totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

example : totalExpression geneOf x 2 = 0 := by
  rw [totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

example : isoformRatio geneOf x 0 = 1 / 6 := by
  rw [isoformRatio, totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

example : isoformRatio geneOf x 4 = 11 / 16 := by
  rw [isoformRatio, totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

/-- The isoform ratios of gene `0` sum to one. -/
example : ∑ k with geneOf k = 0, isoformRatio geneOf x k = 1 :=
  sum_isoformRatio (by
    rw [totalExpression, sum_filter, Fin.sum_univ_five]
    norm_num [geneOf, x])

/-- `drop` chooses the least abundant isoforms `0` and `3`. -/
example : IsLeastAbundantChoice geneOf x drop := by
  intro k
  fin_cases k <;> norm_num [geneOf, x, drop]

/-- Choosing isoform `1` (abundance `3 > 2`) for gene `0` is not a least abundant choice. -/
example : ¬ IsLeastAbundantChoice geneOf x ![1, 3, 4] := by
  intro h
  have := (h 0).2
  norm_num [geneOf, x] at this

/-- Choosing isoform `0` of gene `0` (abundance `2 < 5`) for gene `1` is not a choice of an isoform
of gene `1`. -/
example : ¬ IsLeastAbundantChoice geneOf x ![0, 0, 4] := by
  intro h
  have := (h 3).1
  simp [geneOf] at this

/-- Six features: three total expressions and the ratios of isoforms `1`, `2` and `4`. -/
example : Fintype.card (Feature geneOf drop) = 6 := by
  decide

/-- The ratio of the dropped isoform `0` is not a feature. -/
example : ¬ (0 : Fin 5) ≠ drop (geneOf 0) := by
  decide

example : Feature.gene (geneOf := geneOf) (drop := drop) (.inl 2) = 2 := rfl

example : Feature.gene (geneOf := geneOf) (drop := drop) (.inr ⟨4, by decide⟩) = 1 := rfl

/-- With a `drop` that chooses isoforms of other genes, a ratio feature still has its isoform's
gene: isoform `1` belongs to gene `0`, its gene's chosen isoform `3` to gene `1`. -/
example : Feature.gene (geneOf := geneOf) (drop := ![3, 0, 4]) (.inr ⟨1, by decide⟩) = 0 := rfl

example : Feature.type (geneOf := geneOf) (drop := drop) (.inl 2) = .te := rfl

example : Feature.type (geneOf := geneOf) (drop := drop) (.inr ⟨4, by decide⟩) = .ir := rfl

example : featureValue (geneOf := geneOf) (drop := drop) x (.inl 1) = 16 := by
  rw [featureValue, totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

example : featureValue (geneOf := geneOf) (drop := drop) x (.inr ⟨2, by decide⟩) = 7 / 12 := by
  rw [featureValue, isoformRatio, totalExpression, sum_filter, Fin.sum_univ_five]
  norm_num [geneOf, x]

/-! ### Penalties -/

/-- **Five distinct penalties.** `λ_d = 11`, `λ_s = 2`, `λ_tt = 3`, `λ_ti = 5` and `λ_ii = 7`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def pen : Penalties := ⟨11, 2, 3, 5, 7⟩

/-- **Genes of five penalty-test features.** Genes `0, 0, 1, 1, 2`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def gene5 : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

/-- **Types of five penalty-test features.** Types `TE, IR, TE, IR, IR`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def type5 : Fin 5 → FeatureType := ![.te, .ir, .te, .ir, .ir]

example : pen.cross .te .te = 3 := rfl
example : pen.cross .te .ir = 5 := rfl
example : pen.cross .ir .te = 5 := rfl
example : pen.cross .ir .ir = 7 := rfl

example : penaltyMatrix gene5 type5 pen 0 0 = 11 := by
  simp [penaltyMatrix, pen]

example : penaltyMatrix gene5 type5 pen 0 1 = 2 := by
  simp [penaltyMatrix, pen, gene5]

example : penaltyMatrix gene5 type5 pen 0 2 = 3 := by
  simp [penaltyMatrix, pen, gene5, type5, Penalties.cross]

example : penaltyMatrix gene5 type5 pen 0 3 = 5 := by
  simp [penaltyMatrix, pen, gene5, type5, Penalties.cross]

example : penaltyMatrix gene5 type5 pen 1 2 = 5 := by
  simp [penaltyMatrix, pen, gene5, type5, Penalties.cross]

example : penaltyMatrix gene5 type5 pen 1 3 = 7 := by
  simp [penaltyMatrix, pen, gene5, type5, Penalties.cross]

example : penaltyMatrix gene5 type5 pen 4 3 = 7 := by
  simp [penaltyMatrix, pen, gene5, type5, Penalties.cross]

example : (⟨0, 2, 3, 5, 7⟩ : Penalties).Nonneg := by
  norm_num [Penalties.Nonneg]

example : ¬ (⟨-1, 2, 3, 5, 7⟩ : Penalties).Nonneg := by norm_num [Penalties.Nonneg]
example : ¬ (⟨11, -2, 3, 5, 7⟩ : Penalties).Nonneg := by norm_num [Penalties.Nonneg]
example : ¬ (⟨11, 2, -3, 5, 7⟩ : Penalties).Nonneg := by norm_num [Penalties.Nonneg]
example : ¬ (⟨11, 2, 3, -5, 7⟩ : Penalties).Nonneg := by norm_num [Penalties.Nonneg]
example : ¬ (⟨11, 2, 3, 5, -7⟩ : Penalties).Nonneg := by norm_num [Penalties.Nonneg]

example : (⟨-11, -2, -3, -5, -7⟩ : Penalties).abs = pen := by
  norm_num [Penalties.abs, pen]

/-! ### The objective -/

/-- **A determinant-two precision matrix.** `[[2, -1], [-1, 3/2]]`, with determinant `2`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
noncomputable def Θ₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 3 / 2]

/-- `-log 2 + tr (S Θ₂) + ‖Λ ∘ Θ₂‖₁` with `tr (S Θ₂) = 13 / 2` and `‖Λ ∘ Θ₂‖₁ = 6 + 1/2 + 1/2`;
the entry `-1/2` of `Λ` matters only through `|Λ₀₁ Θ₀₁|`. -/
example : objective !![2, 1; 1, 3] !![3, -1 / 2; 1 / 2, 0] Θ₂ = -log 2 + 27 / 2 := by
  simp only [objective, Θ₂, det_fin_two_of, trace_fin_two, Fin.sum_univ_two,
    hadamard_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  norm_num [abs_of_pos]
  ring

/-! ### Estimates -/

/-- **The objective through the log-likelihood, from the definitions.** Proved here from `objective`
and `gaussLogLik`, not from the library's `objective_eq`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
theorem objective_eq' {ι : Type*} [Fintype ι] [DecidableEq ι] (S Λ Θ : Matrix ι ι ℝ) :
    objective S Λ Θ = -(MathlibExt.Probability.Statistics.GaussianGraphicalModel.gaussLogLik S Θ -
      ∑ r, ∑ c, |Λ r c| * |Θ r c|) := by
  simp only [objective, MathlibExt.Probability.Statistics.GaussianGraphicalModel.gaussLogLik,
    hadamard_apply, abs_mul]
  ring

/-- **Estimates from the base graphical lasso, from the definitions.** A graphical lasso estimate
with penalty matrix `|Λ|` minimizes `objective S Λ`, proved by unfolding `IsEstimate`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1); J. Friedman, T. Hastie and R. Tibshirani,
"Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008), 432–441,
Section 2. -/
theorem isEstimate_of {ι : Type*} [Fintype ι] [DecidableEq ι] {S Λ Θ : Matrix ι ι ℝ}
    (h : IsGraphicalLassoEstimate (of fun r c => |Λ r c|) S Θ) : IsEstimate S Λ Θ := by
  refine ⟨h.1, fun Θ' hΘ' => ?_⟩
  have := h.2 Θ' hΘ'
  simp only [of_apply] at this
  rw [objective_eq', objective_eq']
  linarith

/-- **Genes of two features.** Two features of distinct genes `0` and `1`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def gene2 : Fin 2 → Fin 2 := ![0, 1]

/-- **Types of two features.** A total expression and an isoform ratio.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
def type2 : Fin 2 → FeatureType := ![.te, .ir]

/-- **A two-feature sample covariance.** `S = [[2, 1], [1, 3]]`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (1). -/
def S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]

/-- **The absolute penalty matrix of two features.** For a TE feature and an IR feature of distinct
genes, `|Λ| = [[|λ_d|, |λ_ti|], [|λ_ti|, |λ_d|]]`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equation (2). -/
theorem penaltyMatrix_two (pen : Penalties) :
    (of fun r c => |penaltyMatrix gene2 type2 pen r c|) =
      !![|pen.diag|, |pen.teIR|; |pen.teIR|, |pen.diag|] := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [penaltyMatrix, gene2, type2, Penalties.cross]

/-- **A diagonal estimate without edges.** With `λ_d = 0` and `λ_ti = 2 > |S₀₁|`, the estimate is
`diag (1/2, 1/3)`: `Θ⁻¹ = diag (2, 3)` matches the diagonal of `S`, with `Γ₀₁ = -1/2`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equations (1)–(2); J. Friedman, T. Hastie and R.
Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008),
432–441, Section 2. -/
theorem isEstimate_diag :
    IsEstimate S₂ (penaltyMatrix gene2 type2 ⟨0, 13, 17, 2, 19⟩) !![1 / 2, 0; 0, 1 / 3] := by
  refine isEstimate_of ?_
  rw [penaltyMatrix_two]
  have hΘ : (!![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [show (!![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) =
      diagonal ![1 / 2, 1 / 3] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> norm_num
  have hinv : (!![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2, 0; 0, 3] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hS : S₂.IsSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hP : (!![|(0 : ℝ)|, |2|; |2|, |0|] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  rw [isGraphicalLassoEstimate_iff (fun i j => by fin_cases i <;> fin_cases j <;> simp) hP hS hΘ,
    hinv]
  refine ⟨!![1, -1 / 2; -1 / 2, 1], fun i j h => ?_, fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Real.sign_of_pos]
  · fin_cases i <;> fin_cases j <;> first | (norm_num at h; done) | norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S₂]

/-- **An estimate with one edge.** With `λ_d = 0` and `λ_ti = 1/2 < S₀₁`, the estimate
`[[12, -2], [-2, 8]] / 23` keeps the edge: `Θ⁻¹ = [[2, 1/2], [1/2, 3]]` and `Γ₀₁ = sign Θ₀₁ = -1`.

Source: A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific
regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods,
"Per-tissue Transcriptome-Wide Networks", Equations (1)–(2); J. Friedman, T. Hastie and R.
Tibshirani, "Sparse inverse covariance estimation with the graphical lasso", Biostatistics 9 (2008),
432–441, Section 2. -/
theorem isEstimate_edge :
    IsEstimate S₂ (penaltyMatrix gene2 type2 ⟨0, 13, 17, 1 / 2, 19⟩)
      !![12 / 23, -2 / 23; -2 / 23, 8 / 23] := by
  refine isEstimate_of ?_
  rw [penaltyMatrix_two]
  have hΘ : (!![12 / 23, -2 / 23; -2 / 23, 8 / 23] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    · have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        simp only [not_or, not_not] at h
        exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      rcases hv' with h | h
      · have := pow_pos (abs_pos.2 h) 2
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1), sq_abs (v 0)]
      · have := pow_pos (abs_pos.2 h) 2
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_abs (v 1)]
  have hinv : (!![12 / 23, -2 / 23; -2 / 23, 8 / 23] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![2, 1 / 2; 1 / 2, 3] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hS : S₂.IsSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hP : (!![|(0 : ℝ)|, |1 / 2|; |1 / 2|, |0|] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
    IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  rw [isGraphicalLassoEstimate_iff (fun i j => by fin_cases i <;> fin_cases j <;> simp) hP hS hΘ,
    hinv]
  refine ⟨!![1, -1; -1, 1], fun i j h => ?_, fun i j h => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Real.sign_of_pos, Real.sign_of_neg]
  · fin_cases i <;> fin_cases j <;> norm_num at h
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S₂]

/-- The zero matrix has objective `-log 0 + 2 tr 0 = 0` (Lean's `log 0 = 0`), below the positive
definite minimum `1 + log 2`, but it is not positive definite, so it is not an estimate. -/
example : ¬ IsEstimate (!![2] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := fun h => by
  simpa using h.1.det_pos

/-- The `1 × 1` estimate for `S = 2` without penalty is `1/2`, with objective `1 + log 2`; every
positive definite `θ` has `-log θ + 2 θ ≥ 1 + log 2`. -/
example : IsEstimate (!![2] : Matrix (Fin 1) (Fin 1) ℝ) 0 !![1 / 2] := by
  have hobj : ∀ θ : Matrix (Fin 1) (Fin 1) ℝ, objective !![2] 0 θ = -log (θ 0 0) + 2 * θ 0 0 := by
    intro θ
    simp [objective, det_unique, trace, vecMul, dotProduct]
  refine ⟨?_, fun θ hθ => ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; rfl)
      fun v hv => ?_
    have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exact h)
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, of_apply, cons_val',
      empty_val', cons_val_fin_one]
    nlinarith [mul_self_pos.2 h0]
  · have hpos : 0 < θ 0 0 := hθ.diag_pos
    rw [hobj, hobj]
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < 2 * θ 0 0)
    rw [log_mul two_ne_zero hpos.ne'] at h1
    rw [one_div, log_inv]
    norm_num
    linarith

/-! ### The network and partial correlations -/

example : (markovGraph !![12 / 23, -2 / 23; -2 / 23, 8 / 23] : SimpleGraph (Fin 2)).Adj 0 1 := by
  rw [markovGraph, SimpleGraph.fromRel_adj]
  norm_num

example : ¬ (markovGraph !![1 / 2, 0; 0, 1 / 3] : SimpleGraph (Fin 2)).Adj 0 1 := by
  rw [markovGraph, SimpleGraph.fromRel_adj]
  norm_num

/-- `markovGraph` joins `r` and `c` when either `Θ r c` or `Θ c r` is nonzero. -/
example : (markovGraph !![1, 0; 5, 1] : SimpleGraph (Fin 2)).Adj 0 1 := by
  rw [markovGraph, SimpleGraph.fromRel_adj]
  norm_num

example : ¬ (markovGraph !![1, 5; 5, 1] : SimpleGraph (Fin 2)).Adj 1 1 := by
  rw [markovGraph, SimpleGraph.fromRel_adj]
  norm_num

/-- `-(-2) / √(4 · 9) = 1/3`; the entry `Θ₁₀ = -3` is not read. -/
example : partialCorr !![4, -2; -3, 9] 0 1 = 1 / 3 := by
  have : √((4 : ℝ) * 9) = 6 := by
    rw [show (4 : ℝ) * 9 = 6 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simp only [partialCorr, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  rw [this]
  norm_num

/-! ### The library's results on the fixtures -/

/-- Uniqueness: the edge estimate is the only one. -/
example {Θ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsEstimate S₂ (penaltyMatrix gene2 type2 ⟨0, 13, 17, 1 / 2, 19⟩) Θ) :
    Θ = !![12 / 23, -2 / 23; -2 / 23, 8 / 23] :=
  h.unique isEstimate_edge

/-- On the edge, `|(Θ⁻¹)₀₁ - S₀₁| = |1/2 - 1| = λ_ti`. -/
example : |(!![12 / 23, -2 / 23; -2 / 23, 8 / 23] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 1 - S₂ 0 1| =
    penaltyMatrix gene2 type2 ⟨0, 13, 17, 1 / 2, 19⟩ 0 1 :=
  isEstimate_edge.abs_inv_sub_eq_of_adj (by norm_num [Penalties.Nonneg])
    (IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    ((markovGraph_adj_iff_partialCorr_ne_zero isEstimate_edge.1).2 ⟨by decide, by
      simp only [partialCorr, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one]
      have : 0 < √((12 / 23 : ℝ) * (8 / 23)) := sqrt_pos.2 (by norm_num)
      exact div_ne_zero (by norm_num) this.ne'⟩)

/-- An unpenalized diagonal keeps the variances: `(Θ⁻¹)₁₁ = S₁₁ = 3`. -/
example : (!![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 = S₂ 1 1 :=
  isEstimate_diag.inv_apply_self_of_diag_eq_zero rfl 1

/-- Existence for the singular `S = [[1, 1], [1, 1]]` with `λ_d = 0`. -/
example : ∃! Θ, IsEstimate !![1, 1; 1, 1] (penaltyMatrix gene2 type2 ⟨0, 13, 17, 1 / 2, 19⟩) Θ :=
  existsUnique_isEstimate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [show (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec ![1, 1] ![1, 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec]]
      simpa using posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ))
    (fun r => by fin_cases r <;> norm_num)

/-- Without penalties the singular `S = [[1, 1], [1, 1]]` has no estimate. -/
example (Θ : Matrix (Fin 2) (Fin 2) ℝ) : ¬ IsEstimate !![1, 1; 1, 1] 0 Θ :=
  not_isEstimate_zero_of_det_eq_zero (by simp [det_fin_two_of]) Θ

end DomainsTest.Biology.Transcriptomics.FeatureTypeGraphicalLasso
