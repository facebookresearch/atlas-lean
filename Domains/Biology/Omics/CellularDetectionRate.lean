/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Order.Field.Basic

/-!
# Cellular detection rate

In a cells-by-genes matrix of real expression measurements with a positive number of genes,
count the entries in a cell's row strictly above a single nonnegative background threshold,
and divide by the total number of genes. The resulting fraction is in `[0, 1]`. Fixing the
matrix and threshold gives a column indexed by cells, which can be used unchanged in the
discrete and continuous components of an expression hurdle model. No model fit or choice of
threshold is part of this definition.

## References

- Greg Finak, Andrew McDavid, Masanao Yajima et al., *MAST: a flexible statistical framework for
  assessing transcriptional changes and characterizing heterogeneity in single-cell RNA
  sequencing data*, Genome Biology 16 (2015), article 278, equation (1) and Methods,
  “Single-cell RNA-seq hurdle model.” Additional file 1, §1.3, “Thresholding expression noise
  by adaptive gene pooling,” estimates separate background cutpoints for groups of genes
  binned by median expression. Apply those cutpoints first, setting entries at or below their
  group's cutpoint to zero, and use this definition with threshold zero on the resulting matrix.
-/

namespace Domains.Biology.Omics.CellularDetectionRate

open scoped NNReal

/-- **Cellular detection rate.** In a real cells-by-genes expression matrix `expr` with
`0 < genes`, the detection rate of row `i` is the number of genes `g` for which
`threshold < expr i g`, divided by `genes` as a real number. The same nonnegative `threshold`
is used for every cell and every gene; ties are not detected. In the source's adaptive method,
the background cutpoint varies by group of genes (Additional file 1, §1.3). To use that method,
first set each entry at or below its group's cutpoint to zero, then apply this definition with
`threshold = 0` to the thresholded matrix.

The fraction is in `[0, 1]`; there is no rate for an empty gene panel. For fixed `expr` and
`threshold`, the function of `i` gives the shared detection-rate covariate for the discrete
and continuous components of a two-part expression model, without using fitted parameters.

Source: Finak, McDavid, Yajima et al., *MAST: a flexible statistical framework for assessing
transcriptional changes and characterizing heterogeneity in single-cell RNA sequencing data*,
Genome Biology 16 (2015), article 278, equation (1), Methods “Single-cell RNA-seq hurdle model.” -/
@[expose] public noncomputable def cellularDetectionRate {cells genes : ℕ}
    (expr : Matrix (Fin cells) (Fin genes) ℝ) (threshold : ℝ≥0) (_genes_pos : 0 < genes)
    (i : Fin cells) : ℝ :=
  ((Finset.univ.filter fun g ↦ (threshold : ℝ) < expr i g).card : ℝ) / genes

variable {cells genes : ℕ} {expr : Matrix (Fin cells) (Fin genes) ℝ} {threshold : ℝ≥0}
  (genes_pos : 0 < genes) {i : Fin cells}

/-- **Detection rate as an indicator average.** For a positive number of genes, sum `1` for
measurements strictly above the input threshold and `0` otherwise, and divide by the number
of genes. -/
public theorem cellularDetectionRate_eq_indicator_average :
    cellularDetectionRate expr threshold genes_pos i =
      (∑ g, if (threshold : ℝ) < expr i g then (1 : ℝ) else 0) / genes := by
  unfold cellularDetectionRate
  rw [← Finset.sum_filter]
  simp

/-- **Detection rates lie in the unit interval.** For a nonempty gene panel, the fraction of
measurements strictly above the input threshold is between zero and one, inclusive. -/
public theorem cellularDetectionRate_mem_Icc :
    cellularDetectionRate expr threshold genes_pos i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cellularDetectionRate
  have card_le := Finset.card_le_card
    (Finset.filter_subset (fun g ↦ (threshold : ℝ) < expr i g) Finset.univ)
  have cast_pos : (0 : ℝ) < genes := Nat.cast_pos.mpr genes_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) cast_pos.le, (div_le_iff₀ cast_pos).2 ?_⟩
  simpa only [one_mul, Nat.cast_le, Finset.card_univ, Fintype.card_fin] using card_le

/-- **No detection.** If the gene panel is nonempty and every measurement in the cell is at or
below the input threshold, its detection rate is zero. -/
public theorem cellularDetectionRate_eq_zero_of_forall_le
    (h : ∀ g, expr i g ≤ (threshold : ℝ)) :
    cellularDetectionRate expr threshold genes_pos i = 0 := by
  rw [cellularDetectionRate_eq_indicator_average]
  simp [fun g ↦ not_lt.mpr (h g)]

/-- **Full detection.** If the gene panel is nonempty and every measurement in the cell is
strictly above the input threshold, its detection rate is one. -/
public theorem cellularDetectionRate_eq_one_of_forall_lt
    (h : ∀ g, (threshold : ℝ) < expr i g) :
    cellularDetectionRate expr threshold genes_pos i = 1 := by
  have genes_ne : (genes : ℝ) ≠ 0 := (Nat.cast_pos.mpr genes_pos : (0 : ℝ) < genes).ne'
  rw [cellularDetectionRate_eq_indicator_average]
  simp [h, genes_ne]

end Domains.Biology.Omics.CellularDetectionRate
