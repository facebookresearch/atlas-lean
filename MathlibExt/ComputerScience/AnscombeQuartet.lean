/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Probability.Causality.CausalIdentification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anscombe's quartet: nearly equal summaries, different geometry

This module proves `WantedExt.ComputerScience.AnscombeQuartet.anscombeQuartet`: the four
fixed eleven-point datasets of Anscombe (1973) satisfy common numerical summary bounds
(`WantedExt.ComputerScience.AnscombeQuartet.summaryBounds`) while their unordered point
clouds are pairwise distinct and exhibit four distinct geometric patterns.

`WantedExt.ComputerScience.AnscombeQuartet.commonX` is the shared predictor vector of sets
I-III; `WantedExt.ComputerScience.AnscombeQuartet.x` and
`WantedExt.ComputerScience.AnscombeQuartet.y` tabulate the predictors and responses of all
four sets. `WantedExt.ComputerScience.AnscombeQuartet.centeredSum`,
`WantedExt.ComputerScience.AnscombeQuartet.slope`,
`WantedExt.ComputerScience.AnscombeQuartet.intercept` and
`WantedExt.ComputerScience.AnscombeQuartet.correlation` are the centered sums and the
ordinary least-squares statistics built from them. The geometric predicates
`WantedExt.ComputerScience.AnscombeQuartet.noisyLinearCloud`,
`WantedExt.ComputerScience.AnscombeQuartet.roundedConcaveParabola`,
`WantedExt.ComputerScience.AnscombeQuartet.lineWithOutlier` and
`WantedExt.ComputerScience.AnscombeQuartet.verticalCloudWithLeverage` make the four
scatterplot shapes quantitative, using
`WantedExt.ComputerScience.AnscombeQuartet.linearResidual` and
`WantedExt.ComputerScience.AnscombeQuartet.leverage`.

## Main results

* `WantedExt.ComputerScience.AnscombeQuartet.anscombeQuartet`: every set satisfies
  `WantedExt.ComputerScience.AnscombeQuartet.summaryBounds`, the four point clouds are
  pairwise distinct, and the four geometric predicates hold.

Sources: F. J. Anscombe, "Graphs in statistical analysis", *The American Statistician*
27(1):17–21 (1973), [doi:10.1080/00031305.1973.10478966][anscombe];
R Core Team, [`datasets::anscombe`, R 4.2.3][rdata]; L. D'Agostino McGowan,
[*quartets*, version 0.1.1][quartets], `anscombe_quartet`; L. J. Revell et al.,
"Graphs in phylogenetic comparative analysis: Anscombe's quartet revisited", *Methods in
Ecology and Evolution* 9(10):2145–2154 (2018), Introduction and Figure 1,
[doi:10.1111/2041-210X.13067][revell].

[anscombe]: https://doi.org/10.1080/00031305.1973.10478966
[rdata]: https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/data/anscombe.R
[quartets]: https://cran.r-project.org/web/packages/quartets/quartets.pdf
[revell]: https://doi.org/10.1111/2041-210X.13067 -/

@[expose] public section

namespace WantedExt.ComputerScience.AnscombeQuartet

noncomputable section

open scoped BigOperators
open MathlibExt.Probability.Causality (popMean popVar)

def commonX : Fin 11 → ℝ := ![10, 8, 13, 9, 11, 14, 6, 4, 12, 7, 5]

def x : Fin 4 → Fin 11 → ℝ :=
  ![commonX, commonX, commonX, ![8, 8, 8, 8, 8, 8, 8, 19, 8, 8, 8]]

def y : Fin 4 → Fin 11 → ℝ :=
  ![![8.04, 6.95, 7.58, 8.81, 8.33, 9.96, 7.24, 4.26, 10.84, 4.82, 5.68],
    ![9.14, 8.14, 8.74, 8.77, 9.26, 8.10, 6.13, 3.10, 9.13, 7.26, 4.74],
    ![7.46, 6.77, 12.74, 7.11, 7.81, 8.84, 6.08, 5.39, 8.15, 6.42, 5.73],
    ![6.58, 5.76, 7.71, 8.84, 8.47, 7.04, 5.25, 12.50, 5.56, 7.91, 6.89]]

def centeredSum (u v : Fin 11 → ℝ) : ℝ :=
  ∑ i, (u i - popMean u) * (v i - popMean v)

def slope (k : Fin 4) : ℝ := centeredSum (x k) (y k) / centeredSum (x k) (x k)

def intercept (k : Fin 4) : ℝ := popMean (y k) - slope k * popMean (x k)

def correlation (k : Fin 4) : ℝ :=
  centeredSum (x k) (y k) / Real.sqrt (centeredSum (x k) (x k) * centeredSum (y k) (y k))

def summaryBounds (k : Fin 4) : Prop :=
  popMean (x k) = 9 ∧ popVar (x k) = 11 ∧
  |popMean (y k) - 7.5| ≤ 1 / 1000 ∧
  4.12 ≤ popVar (y k) ∧ popVar (y k) ≤ 4.13 ∧
  |Real.sqrt (popVar (y k)) - 2.03| ≤ 1 / 500 ∧
  |slope k - 0.5| ≤ 3 / 10000 ∧ |intercept k - 3| ≤ 3 / 1000 ∧
  |correlation k - 0.816| ≤ 3 / 5000 ∧ |correlation k ^ 2 - 0.67| ≤ 1 / 250

def linearResidual (i : Fin 11) : ℝ := y 0 i - (3 + 0.5 * x 0 i)

def noisyLinearCloud : Prop :=
  (∀ i, |linearResidual i| ≤ 2) ∧
  (∃ i j, i ≠ j ∧ 1 ≤ linearResidual i ∧ 1 ≤ linearResidual j) ∧
  (∃ i j, i ≠ j ∧ linearResidual i ≤ -1 ∧ linearResidual j ≤ -1) ∧
  ¬ ∃ a b c : ℝ, ∀ i, |y 0 i - (a * x 0 i ^ 2 + b * x 0 i + c)| ≤ 1 / 2

def roundedConcaveParabola : Prop :=
  (-0.1267 : ℝ) < 0 ∧
  ∀ i, |y 1 i - (-0.1267 * x 1 i ^ 2 + 2.7808 * x 1 i - 5.9955)| ≤ 13 / 5000

def lineWithOutlier : Prop :=
  (∀ i : Fin 11, i ≠ 2 → |y 2 i - (4 + 0.345 * x 2 i)| ≤ 3 / 200) ∧
  x 2 2 = 13 ∧ y 2 2 = 12.74 ∧ |y 2 2 - (4 + 0.345 * x 2 2)| = 851 / 200

/-- Diagonal leverage scores of the simple linear regression with an intercept fitted to quartet
sample $k$ ($k = 0, 1, 2, 3$ for sets I–IV): for its eleven predictor values
$x_{k,0}, \ldots, x_{k,10}$, with mean $\bar x = (x_{k,0} + \cdots + x_{k,10})/11$
(`Causality.popMean`) and unnormalized centered sum of squares
$S_{xx} = \sum_j (x_{k,j} - \bar x)^2$, the leverage of observation $i$ is
$h_i = 1/11 + (x_{k,i} - \bar x)^2/S_{xx}$. For set IV ($k = 3$), ten points have $x = 8$ and one
has $x = 19$, so $\bar x = 9$ and $S_{xx} = 110$; the ten points have leverage $1/11 + 1/110 = 1/10$
and the point at $x = 19$ has leverage $1/11 + 100/110 = 1$. -/
def leverage (k : Fin 4) (i : Fin 11) : ℝ :=
  1 / 11 + (x k i - popMean (x k)) ^ 2 / centeredSum (x k) (x k)

def verticalCloudWithLeverage : Prop :=
  (∀ i : Fin 11, i ≠ 7 → x 3 i = 8 ∧ leverage 3 i = 1 / 10) ∧
  x 3 7 = 19 ∧ y 3 7 = 12.50 ∧ leverage 3 7 = 1

/-- Set I uses the shared predictor vector. -/
private lemma x_eq0 : x 0 = commonX := rfl

/-- Set II uses the shared predictor vector. -/
private lemma x_eq1 : x 1 = commonX := rfl

/-- Set III uses the shared predictor vector. -/
private lemma x_eq2 : x 2 = commonX := rfl

/-- Set IV predictors: ten eights and one nineteen. -/
private lemma x_eq3 : x 3 = ![8, 8, 8, 8, 8, 8, 8, 19, 8, 8, 8] := rfl

/-- Set I responses. -/
private lemma y_eq0 : y 0 = ![8.04, 6.95, 7.58, 8.81, 8.33, 9.96, 7.24, 4.26, 10.84,
    4.82, 5.68] := rfl

/-- Set II responses. -/
private lemma y_eq1 : y 1 = ![9.14, 8.14, 8.74, 8.77, 9.26, 8.10, 6.13, 3.10, 9.13,
    7.26, 4.74] := rfl

/-- Set III responses. -/
private lemma y_eq2 : y 2 = ![7.46, 6.77, 12.74, 7.11, 7.81, 8.84, 6.08, 5.39, 8.15,
    6.42, 5.73] := rfl

/-- Set IV responses. -/
private lemma y_eq3 : y 3 = ![6.58, 5.76, 7.71, 8.84, 8.47, 7.04, 5.25, 12.50, 5.56,
    7.91, 6.89] := rfl

/-- Set I predictors sum to 99, so their mean is nine. -/
private lemma meanX0 : popMean (x 0) = 9 := by
  unfold popMean
  simp [x_eq0, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set II predictors have mean nine. -/
private lemma meanX1 : popMean (x 1) = 9 := by
  unfold popMean
  simp [x_eq1, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set III predictors have mean nine. -/
private lemma meanX2 : popMean (x 2) = 9 := by
  unfold popMean
  simp [x_eq2, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set IV predictors sum to 99, so their mean is nine. -/
private lemma meanX3 : popMean (x 3) = 9 := by
  unfold popMean
  simp [x_eq3, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set I responses sum to 82.51. -/
private lemma meanY0 : popMean (y 0) = 8251 / 1100 := by
  unfold popMean
  simp [y_eq0, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set II responses sum to 82.51. -/
private lemma meanY1 : popMean (y 1) = 8251 / 1100 := by
  unfold popMean
  simp [y_eq1, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set III responses sum to 82.5, so their mean is exactly 7.5. -/
private lemma meanY2 : popMean (y 2) = 15 / 2 := by
  unfold popMean
  simp [y_eq2, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set IV responses sum to 82.51. -/
private lemma meanY3 : popMean (y 3) = 8251 / 1100 := by
  unfold popMean
  simp [y_eq3, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set I predictors have sample variance eleven. -/
private lemma varX0 : popVar (x 0) = 11 := by
  unfold popVar
  rw [meanX0]
  simp [x_eq0, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set II predictors have sample variance eleven. -/
private lemma varX1 : popVar (x 1) = 11 := by
  unfold popVar
  rw [meanX1]
  simp [x_eq1, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set III predictors have sample variance eleven. -/
private lemma varX2 : popVar (x 2) = 11 := by
  unfold popVar
  rw [meanX2]
  simp [x_eq2, commonX, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Set IV predictors have sample variance eleven. -/
private lemma varX3 : popVar (x 3) = 11 := by
  unfold popVar
  rw [meanX3]
  simp [x_eq3, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Exact sample variance of the set I responses. -/
private lemma varY0 : popVar (y 0) = 1134999 / 275000 := by
  unfold popVar
  rw [meanY0]
  simp [y_eq0, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Exact sample variance of the set II responses. -/
private lemma varY1 : popVar (y 1) = 567549 / 137500 := by
  unfold popVar
  rw [meanY1]
  simp [y_eq1, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Exact sample variance of the set III responses. -/
private lemma varY2 : popVar (y 2) = 206131 / 50000 := by
  unfold popVar
  rw [meanY2]
  simp [y_eq2, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Exact sample variance of the set IV responses. -/
private lemma varY3 : popVar (y 3) = 2267787 / 550000 := by
  unfold popVar
  rw [meanY3]
  simp [y_eq3, Fin.sum_univ_succ, Fintype.card_fin]
  norm_num

/-- Unnormalized predictor sum of squares for set I. -/
private lemma sxx0 : centeredSum (x 0) (x 0) = 110 := by
  unfold centeredSum
  rw [meanX0]
  simp [x_eq0, commonX, Fin.sum_univ_succ]
  norm_num

/-- Unnormalized predictor sum of squares for set II. -/
private lemma sxx1 : centeredSum (x 1) (x 1) = 110 := by
  unfold centeredSum
  rw [meanX1]
  simp [x_eq1, commonX, Fin.sum_univ_succ]
  norm_num

/-- Unnormalized predictor sum of squares for set III. -/
private lemma sxx2 : centeredSum (x 2) (x 2) = 110 := by
  unfold centeredSum
  rw [meanX2]
  simp [x_eq2, commonX, Fin.sum_univ_succ]
  norm_num

/-- Unnormalized predictor sum of squares for set IV. -/
private lemma sxx3 : centeredSum (x 3) (x 3) = 110 := by
  unfold centeredSum
  rw [meanX3]
  simp [x_eq3, Fin.sum_univ_succ]
  norm_num

/-- Exact centered cross sum for set I. -/
private lemma sxy0 : centeredSum (x 0) (y 0) = 5501 / 100 := by
  unfold centeredSum
  rw [meanX0, meanY0]
  simp [x_eq0, y_eq0, commonX, Fin.sum_univ_succ]
  norm_num

/-- Exact centered cross sum for set II. -/
private lemma sxy1 : centeredSum (x 1) (y 1) = 55 := by
  unfold centeredSum
  rw [meanX1, meanY1]
  simp [x_eq1, y_eq1, commonX, Fin.sum_univ_succ]
  norm_num

/-- Exact centered cross sum for set III. -/
private lemma sxy2 : centeredSum (x 2) (y 2) = 5497 / 100 := by
  unfold centeredSum
  rw [meanX2, meanY2]
  simp [x_eq2, y_eq2, commonX, Fin.sum_univ_succ]
  norm_num

/-- Exact centered cross sum for set IV. -/
private lemma sxy3 : centeredSum (x 3) (y 3) = 5499 / 100 := by
  unfold centeredSum
  rw [meanX3, meanY3]
  simp [x_eq3, y_eq3, Fin.sum_univ_succ]
  norm_num

/-- Exact unnormalized response sum of squares for set I. -/
private lemma syy0 : centeredSum (y 0) (y 0) = 1134999 / 27500 := by
  unfold centeredSum
  rw [meanY0]
  simp [y_eq0, Fin.sum_univ_succ]
  norm_num

/-- Exact unnormalized response sum of squares for set II. -/
private lemma syy1 : centeredSum (y 1) (y 1) = 567549 / 13750 := by
  unfold centeredSum
  rw [meanY1]
  simp [y_eq1, Fin.sum_univ_succ]
  norm_num

/-- Exact unnormalized response sum of squares for set III. -/
private lemma syy2 : centeredSum (y 2) (y 2) = 206131 / 5000 := by
  unfold centeredSum
  rw [meanY2]
  simp [y_eq2, Fin.sum_univ_succ]
  norm_num

/-- Exact unnormalized response sum of squares for set IV. -/
private lemma syy3 : centeredSum (y 3) (y 3) = 2267787 / 55000 := by
  unfold centeredSum
  rw [meanY3]
  simp [y_eq3, Fin.sum_univ_succ]
  norm_num

/-- A square root sandwiched by roots of rational bounds. -/
private lemma sqrt_sandwich {v lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ v) (hhi : v ≤ hi ^ 2) : lo ≤ Real.sqrt v ∧ Real.sqrt v ≤ hi := by
  constructor
  · calc lo = Real.sqrt (lo ^ 2) := (Real.sqrt_sq hlo0).symm
      _ ≤ Real.sqrt v := Real.sqrt_le_sqrt hlo
  · calc Real.sqrt v ≤ Real.sqrt (hi ^ 2) := Real.sqrt_le_sqrt hhi
      _ = hi := Real.sqrt_sq hhi0

/-- An absolute deviation bound from a two-sided bound. -/
private lemma abs_sub_le_of_mem_Icc {z c e lo hi : ℝ} (hlo : lo ≤ z) (hhi : z ≤ hi)
    (h1 : c - e ≤ lo) (h2 : hi ≤ c + e) : |z - c| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

/-- Response standard deviation bound from variance bounds. -/
private lemma sqrt_var_bound {v : ℝ} (hlo : (2.028 : ℝ) ^ 2 ≤ v) (hhi : v ≤ (2.032 : ℝ) ^ 2) :
    |Real.sqrt v - 2.03| ≤ 1 / 500 := by
  obtain ⟨glo, ghi⟩ := sqrt_sandwich (by norm_num) (by norm_num) hlo hhi
  exact abs_sub_le_of_mem_Icc glo ghi (by norm_num) (by norm_num)

/-- Correlation and squared-correlation bounds from bounds on the squared value. -/
private lemma corr_bounds {r q : ℝ} (hr0 : 0 ≤ r) (hrsq : r ^ 2 = q)
    (hlo : (0.8154 : ℝ) ^ 2 ≤ q) (hhi : q ≤ (0.8166 : ℝ) ^ 2)
    (hlo2 : (0.666 : ℝ) ≤ q) (hhi2 : q ≤ 0.674) :
    |r - 0.816| ≤ 3 / 5000 ∧ |r ^ 2 - 0.67| ≤ 1 / 250 := by
  have hrr : r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
  rw [← hrsq] at hlo hhi
  obtain ⟨glo, ghi⟩ := sqrt_sandwich (by norm_num) (by norm_num) hlo hhi
  rw [← hrr] at glo ghi
  refine ⟨abs_sub_le_of_mem_Icc glo ghi (by norm_num) (by norm_num), ?_⟩
  rw [hrsq]
  exact abs_sub_le_of_mem_Icc hlo2 hhi2 (by norm_num) (by norm_num)

/-- Set I satisfies the common summary bounds. -/
private lemma summary0 : summaryBounds 0 := by
  unfold summaryBounds correlation intercept slope
  rw [meanX0, meanY0, varX0, varY0, sxx0, sxy0, syy0]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · exact sqrt_var_bound (by norm_num) (by norm_num)
  · norm_num
  · norm_num
  · have hD0 : (0 : ℝ) ≤ 110 * (1134999 / 27500) := by norm_num
    have hr0 : (0 : ℝ) ≤ (5501 / 100) / Real.sqrt (110 * (1134999 / 27500)) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hrsq : ((5501 / 100) / Real.sqrt (110 * (1134999 / 27500)) : ℝ) ^ 2
        = (5501 / 100) ^ 2 / (110 * (1134999 / 27500)) := by
      rw [div_pow, Real.sq_sqrt hD0]
    exact corr_bounds hr0 hrsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Set II satisfies the common summary bounds. -/
private lemma summary1 : summaryBounds 1 := by
  unfold summaryBounds correlation intercept slope
  rw [meanX1, meanY1, varX1, varY1, sxx1, sxy1, syy1]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · exact sqrt_var_bound (by norm_num) (by norm_num)
  · norm_num
  · norm_num
  · have hD0 : (0 : ℝ) ≤ 110 * (567549 / 13750) := by norm_num
    have hr0 : (0 : ℝ) ≤ 55 / Real.sqrt (110 * (567549 / 13750)) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hrsq : (55 / Real.sqrt (110 * (567549 / 13750)) : ℝ) ^ 2
        = 55 ^ 2 / (110 * (567549 / 13750)) := by
      rw [div_pow, Real.sq_sqrt hD0]
    exact corr_bounds hr0 hrsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Set III satisfies the common summary bounds. -/
private lemma summary2 : summaryBounds 2 := by
  unfold summaryBounds correlation intercept slope
  rw [meanX2, meanY2, varX2, varY2, sxx2, sxy2, syy2]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · exact sqrt_var_bound (by norm_num) (by norm_num)
  · norm_num
  · norm_num
  · have hD0 : (0 : ℝ) ≤ 110 * (206131 / 5000) := by norm_num
    have hr0 : (0 : ℝ) ≤ (5497 / 100) / Real.sqrt (110 * (206131 / 5000)) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hrsq : ((5497 / 100) / Real.sqrt (110 * (206131 / 5000)) : ℝ) ^ 2
        = (5497 / 100) ^ 2 / (110 * (206131 / 5000)) := by
      rw [div_pow, Real.sq_sqrt hD0]
    exact corr_bounds hr0 hrsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Set IV satisfies the common summary bounds. -/
private lemma summary3 : summaryBounds 3 := by
  unfold summaryBounds correlation intercept slope
  rw [meanX3, meanY3, varX3, varY3, sxx3, sxy3, syy3]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · exact sqrt_var_bound (by norm_num) (by norm_num)
  · norm_num
  · norm_num
  · have hD0 : (0 : ℝ) ≤ 110 * (2267787 / 55000) := by norm_num
    have hr0 : (0 : ℝ) ≤ (5499 / 100) / Real.sqrt (110 * (2267787 / 55000)) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hrsq : ((5499 / 100) / Real.sqrt (110 * (2267787 / 55000)) : ℝ) ^ 2
        = (5499 / 100) ^ 2 / (110 * (2267787 / 55000)) := by
      rw [div_pow, Real.sq_sqrt hD0]
    exact corr_bounds hr0 hrsq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Sets I and II have different point clouds: `(10, 8.04)` is only in set I. -/
private lemma clouds01 :
    Set.range (fun i => (x 0 i, y 0 i)) ≠ Set.range (fun i => (x 1 i, y 1 i)) := by
  intro h
  have hmem : ((10, 8.04) : ℝ × ℝ) ∈ Set.range (fun i => (x 0 i, y 0 i)) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq1, y_eq1, commonX] at hi; norm_num at hi

/-- Sets I and III have different point clouds: `(10, 8.04)` is only in set I. -/
private lemma clouds02 :
    Set.range (fun i => (x 0 i, y 0 i)) ≠ Set.range (fun i => (x 2 i, y 2 i)) := by
  intro h
  have hmem : ((10, 8.04) : ℝ × ℝ) ∈ Set.range (fun i => (x 0 i, y 0 i)) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq2, y_eq2, commonX] at hi; norm_num at hi

/-- Sets I and IV have different point clouds: `(10, 8.04)` is only in set I. -/
private lemma clouds03 :
    Set.range (fun i => (x 0 i, y 0 i)) ≠ Set.range (fun i => (x 3 i, y 3 i)) := by
  intro h
  have hmem : ((10, 8.04) : ℝ × ℝ) ∈ Set.range (fun i => (x 0 i, y 0 i)) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq3, y_eq3] at hi

/-- Sets II and III have different point clouds: `(10, 9.14)` is only in set II. -/
private lemma clouds12 :
    Set.range (fun i => (x 1 i, y 1 i)) ≠ Set.range (fun i => (x 2 i, y 2 i)) := by
  intro h
  have hmem : ((10, 9.14) : ℝ × ℝ) ∈ Set.range (fun i => (x 1 i, y 1 i)) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq2, y_eq2, commonX] at hi; norm_num at hi

/-- Sets II and IV have different point clouds: `(10, 9.14)` is only in set II. -/
private lemma clouds13 :
    Set.range (fun i => (x 1 i, y 1 i)) ≠ Set.range (fun i => (x 3 i, y 3 i)) := by
  intro h
  have hmem : ((10, 9.14) : ℝ × ℝ) ∈ Set.range (fun i => (x 1 i, y 1 i)) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq3, y_eq3] at hi

/-- Sets III and IV have different point clouds: `(13, 12.74)` is only in set III. -/
private lemma clouds23 :
    Set.range (fun i => (x 2 i, y 2 i)) ≠ Set.range (fun i => (x 3 i, y 3 i)) := by
  intro h
  have hmem : ((13, 12.74) : ℝ × ℝ) ∈ Set.range (fun i => (x 2 i, y 2 i)) := ⟨2, rfl⟩
  rw [h] at hmem
  obtain ⟨i, hi⟩ := hmem
  fin_cases i <;> simp [x_eq3, y_eq3] at hi

/-- Set I is a noisy linear cloud. The quadratic obstruction comes from the second
differences of the responses at `x = 4, 5, 6` and at `x = 6, 7, 8`: they are `0.14`
and `4.55`, while a quadratic fitting within `1 / 2` would force both to lie within
`2` of twice its leading coefficient. -/
private lemma geomNoisy : noisyLinearCloud := by
  unfold noisyLinearCloud
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [linearResidual, x_eq0, y_eq0, commonX] <;> norm_num
  · refine ⟨3, 8, by decide, ?_, ?_⟩
    · have hx : x 0 3 = 9 := rfl
      have hy : y 0 3 = 8.81 := rfl
      unfold linearResidual
      rw [hx, hy]
      norm_num
    · have hx : x 0 8 = 12 := rfl
      have hy : y 0 8 = 10.84 := rfl
      unfold linearResidual
      rw [hx, hy]
      norm_num
  · refine ⟨2, 9, by decide, ?_, ?_⟩
    · have hx : x 0 2 = 13 := rfl
      have hy : y 0 2 = 7.58 := rfl
      unfold linearResidual
      rw [hx, hy]
      norm_num
    · have hx : x 0 9 = 7 := rfl
      have hy : y 0 9 = 4.82 := rfl
      unfold linearResidual
      rw [hx, hy]
      norm_num
  · rintro ⟨a, b, c, h⟩
    have hx7 : x 0 7 = 4 := rfl
    have hy7 : y 0 7 = 4.26 := rfl
    have hx10 : x 0 10 = 5 := rfl
    have hy10 : y 0 10 = 5.68 := rfl
    have hx6 : x 0 6 = 6 := rfl
    have hy6 : y 0 6 = 7.24 := rfl
    have hx9 : x 0 9 = 7 := rfl
    have hy9 : y 0 9 = 4.82 := rfl
    have hx1 : x 0 1 = 8 := rfl
    have hy1 : y 0 1 = 6.95 := rfl
    have h7 := h 7
    have h10 := h 10
    have h6 := h 6
    have h9 := h 9
    have h1 := h 1
    rw [hx7, hy7] at h7
    rw [hx10, hy10] at h10
    rw [hx6, hy6] at h6
    rw [hx9, hy9] at h9
    rw [hx1, hy1] at h1
    simp only [abs_le] at h7 h10 h6 h9 h1
    linarith

/-- Set II lies within `0.0026` of a concave parabola. -/
private lemma geomParabola : roundedConcaveParabola := by
  unfold roundedConcaveParabola
  refine ⟨by norm_num, ?_⟩
  intro i
  fin_cases i <;> simp [x_eq1, y_eq1, commonX] <;> norm_num

/-- Set III lies near a line except for its outlier at `(13, 12.74)`. -/
private lemma geomOutlier : lineWithOutlier := by
  unfold lineWithOutlier
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro i hi
    revert hi
    fin_cases i <;> intro hi <;> first
      | exact (hi rfl).elim
      | (simp [x_eq2, y_eq2, commonX]; norm_num)
  · have hx : x 2 2 = 13 := rfl
    have hy : y 2 2 = 12.74 := rfl
    rw [hx, hy]
    norm_num

/-- Set IV has ten points at `x = 8` and one leverage-one point at `(19, 12.50)`. -/
private lemma geomLeverage : verticalCloudWithLeverage := by
  unfold verticalCloudWithLeverage
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro i hi
    revert hi
    fin_cases i <;> intro hi <;> first
      | exact (hi rfl).elim
      | (unfold leverage; rw [meanX3, sxx3]; simp [x_eq3]; norm_num)
  · unfold leverage
    rw [meanX3, sxx3]
    have hx : x 3 7 = 19 := rfl
    rw [hx]
    norm_num

/-- Anscombe's four fixed eleven-point samples satisfy common numerical summary bounds while
their point clouds differ pairwise and exhibit four distinct geometric patterns. Indices
`0, 1, 2, 3` denote sets I–IV; observation indices are also zero-based. Decimal literals are
exact real numbers. Means are `Causality.popMean` (dividing by eleven), sample variances are
`Causality.popVar` (dividing by ten), and correlation uses the unnormalized centered sums.
Slopes and intercepts are the ordinary least-squares formulas `b = S_xy/S_xx` and `c = ȳ - b x̄`.

The bounds in `summaryBounds` make the sources' rounded summaries precise, without asserting
exact equality of the response statistics. The geometric predicates are explicit quantitative
surrogates chosen for the tabulated data, not coefficients or tolerances quoted by the sources:
I has residuals from `3 + 0.5x` bounded by two, at least two residuals of each sign with magnitude
at least one, and no quadratic uniformly within one half. II is within `0.0026` of the concave
quadratic `-0.1267x² + 2.7808x - 5.9955`. III is within `0.015` of `4 + 0.345x` except for
`(13, 12.74)`, whose residual magnitude is `4.255`. IV has ten points at `x = 8`, each with
leverage `0.1`, and `(19, 12.50)` with leverage one.

Sources: F. J. Anscombe, "Graphs in statistical analysis", *The American Statistician*
27(1):17–21 (1973), [doi:10.1080/00031305.1973.10478966][anscombe];
R Core Team, [`datasets::anscombe`, R 4.2.3][rdata]; L. D'Agostino McGowan,
[*quartets*, version 0.1.1][quartets], `anscombe_quartet`; L. J. Revell et al.,
"Graphs in phylogenetic comparative analysis: Anscombe's quartet revisited", *Methods in
Ecology and Evolution* 9(10):2145–2154 (2018), Introduction and Figure 1,
[doi:10.1111/2041-210X.13067][revell].

[anscombe]: https://doi.org/10.1080/00031305.1973.10478966
[rdata]: https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/data/anscombe.R
[quartets]: https://cran.r-project.org/web/packages/quartets/quartets.pdf
[revell]: https://doi.org/10.1111/2041-210X.13067 -/
public theorem anscombeQuartet :
  (∀ k : Fin 4, summaryBounds k) ∧
  (∀ k l : Fin 4, k ≠ l →
    Set.range (fun i => (x k i, y k i)) ≠ Set.range (fun i => (x l i, y l i))) ∧
  noisyLinearCloud ∧ roundedConcaveParabola ∧ lineWithOutlier ∧ verticalCloudWithLeverage := by
  refine ⟨?_, ?_, geomNoisy, geomParabola, geomOutlier, geomLeverage⟩
  · intro k
    fin_cases k <;> first
      | exact summary0
      | exact summary1
      | exact summary2
      | exact summary3
  · intro k l hkl
    revert hkl
    fin_cases k <;> fin_cases l <;> intro hkl <;> first
      | exact (hkl rfl).elim
      | exact clouds01
      | exact fun h => clouds01 h.symm
      | exact clouds02
      | exact fun h => clouds02 h.symm
      | exact clouds03
      | exact fun h => clouds03 h.symm
      | exact clouds12
      | exact fun h => clouds12 h.symm
      | exact clouds13
      | exact fun h => clouds13 h.symm
      | exact clouds23
      | exact fun h => clouds23 h.symm

end

end WantedExt.ComputerScience.AnscombeQuartet
