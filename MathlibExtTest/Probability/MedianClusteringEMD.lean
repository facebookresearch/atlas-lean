/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MedianClusteringEMD

/-! # Tests for one-dimensional median clustering -/

open MathlibExt.Probability.MedianClusteringEMD
open MathlibExt.Probability.Statistics.Measurement

noncomputable section

-- The two-site family has mass `p` at zero and mass `1 - p` at one.
private def twoSite (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Clustering where
  locations := {0, 1}
  weight t := if t = 0 then p else 1 - p
  nonneg t _ := by split <;> first | exact hp.1 | exact sub_nonneg.mpr hp.2
  total := by simp [zero_ne_one]

private theorem cdf_twoSite (p : ℝ) (hp : p ∈ Set.Icc 0 1) (x : ℝ) :
    (twoSite p hp).cdf x = if x < 0 then 0 else if x < 1 then p else 1 := by
  by_cases hx : x < 0
  · have hx' : x < 1 := hx.trans zero_lt_one
    simp [Clustering.cdf, twoSite, Finset.sum_filter, hx, hx.not_ge, hx'.not_ge]
  · by_cases hy : x < 1
    · simp [Clustering.cdf, twoSite, Finset.sum_filter, hx, hy, le_of_not_gt hx, hy.not_ge]
    · simp [Clustering.cdf, twoSite, Finset.sum_filter, hx, hy, le_of_not_gt hx, le_of_not_gt hy]

private theorem emd_twoSite (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    emd (twoSite p hp) (twoSite q hq) = |p - q| := by
  rw [emd_eq_rectangleSum_of_grid _ _ [0, 1] (by simp) (by simp [twoSite]) (by simp [twoSite])]
  norm_num [rectangleSum, cdf_twoSite]

-- Degenerate samples: one arbitrary input, and arbitrarily many identical inputs.
example (C : Fin 1 → Clustering) (x : ℝ) : (medianClustering C).cdf x = (C 0).cdf x := by
  rw [cdf_medianClustering]
  change (C _).cdf x = (C 0).cdf x
  exact congrArg (fun i => (C i).cdf x) (Subsingleton.elim _ _)

example (n : ℕ) (C : Clustering) (x : ℝ) :
    (medianClustering (fun _ : Fin (n + 1) => C)).cdf x = C.cdf x := by
  rw [cdf_medianClustering]
  rfl

private def rightAtom := twoSite 0 (by constructor <;> norm_num)
private def quarter := twoSite (1 / 4) (by constructor <;> norm_num)
private def leftAtom := twoSite 1 (by constructor <;> norm_num)
private def oddSample : Fin 3 → Clustering := ![rightAtom, quarter, leftAtom]
private def evenSample : Fin 2 → Clustering := ![rightAtom, leftAtom]
private def meanCDF := twoSite (5 / 12) (by constructor <;> norm_num)
private def halfMass := twoSite (1 / 2) (by constructor <;> norm_num)

private theorem cdf_twoSite_mono {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (h : p ≤ q) (x : ℝ) : (twoSite p hp).cdf x ≤ (twoSite q hq).cdf x := by
  rw [cdf_twoSite, cdf_twoSite]
  split <;> first | rfl | split <;> first | rfl | exact h

private theorem median_sorted {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ)
    (h : Monotone (fun i => (C i).cdf x)) :
    (medianClustering C).cdf x = (C ⟨n / 2, by omega⟩).cdf x := by
  rw [cdf_medianClustering]
  simp [medianCDF, lowerMedian, orderStatistic, Tuple.sort_eq_refl_iff_monotone.mpr h]

private theorem odd_median (x : ℝ) : (medianClustering oddSample).cdf x = quarter.cdf x := by
  apply median_sorted (n := 2)
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i <;> apply cdf_twoSite_mono <;> norm_num

-- For two inputs choose the lower CDF, not their pointwise average or upper CDF.
private theorem even_median (x : ℝ) : (medianClustering evenSample).cdf x = rightAtom.cdf x := by
  apply median_sorted (n := 1)
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i
  apply cdf_twoSite_mono <;> norm_num [Set.mem_Icc]

-- The comparison is with the actual pointwise arithmetic mean of these three CDFs.
example (x : ℝ) : meanCDF.cdf x = (∑ i, (oddSample i).cdf x) / 3 := by
  simp only [Fin.sum_univ_succ, oddSample, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, rightAtom, quarter, leftAtom, meanCDF,
    cdf_twoSite]
  by_cases hx : x < 0 <;> by_cases hy : x < 1 <;> norm_num [hx, hy]

private theorem emd_congr_right (A B D : Clustering) (h : ∀ x, B.cdf x = D.cdf x) :
    emd A B = emd A D := by simp only [emd, h]

-- Three clusterings: total cost 1 at the median versus 7/6 at the mean.
private theorem odd_cost : (∑ i, emd (oddSample i) (medianClustering oddSample)) = 1 := by
  simp_rw [emd_congr_right _ _ _ odd_median]
  norm_num [Fin.sum_univ_succ, oddSample, rightAtom, quarter, leftAtom, emd_twoSite]

private theorem mean_cost : (∑ i, emd (oddSample i) meanCDF) = 7 / 6 := by
  norm_num [Fin.sum_univ_succ, oddSample, rightAtom, quarter, leftAtom, meanCDF, emd_twoSite]

example : (∑ i, emd (oddSample i) (medianClustering oddSample)) <
    ∑ i, emd (oddSample i) meanCDF := by
  rw [odd_cost, mean_cost]
  norm_num

-- With two clusterings the lower median wins weakly, not strictly: the midpoint ties it.
example : (∑ i, emd (evenSample i) (medianClustering evenSample)) = 1 ∧
    (∑ i, emd (evenSample i) halfMass) = 1 := by
  simp_rw [emd_congr_right _ _ _ even_median]
  norm_num [Fin.sum_univ_succ, evenSample, leftAtom, rightAtom, halfMass, emd_twoSite]

-- A crossing pair: neither input supplies the lower CDF on both finite intervals.
private def wide : Clustering where
  locations := {0, 3}
  weight _ := 1 / 2
  nonneg _ _ := by norm_num
  total := by norm_num

private theorem lowerMedian_pair (v : Fin 2 → ℝ) : lowerMedian v = min (v 0) (v 1) := by
  let e := Tuple.sort v
  change v (e 0) = _
  have h (i : Fin 2) : v (e 0) ≤ v i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    exact Tuple.monotone_sort v (Fin.zero_le j)
  apply le_antisymm (le_min (h 0) (h 1))
  generalize e 0 = j
  fin_cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

private def crossing : Fin 2 → Clustering := ![quarter, wide]

-- Values *at* the pooled jumps check the right-continuous convention.
example : (medianClustering crossing).cdf 0 = 1 / 4 ∧
    (medianClustering crossing).cdf 1 = 1 / 2 ∧ (medianClustering crossing).cdf 3 = 1 := by
  simp only [cdf_medianClustering, medianCDF, lowerMedian_pair, crossing, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num [wide, quarter, twoSite, Clustering.cdf, Finset.filter_insert,
    Finset.filter_singleton]

-- Directly exercise the sorted-union formula. The two nonzero rectangles have widths 1 and 2.
example : emd quarter wide = 5 / 4 := by
  rw [emd_eq_rectangleSum]
  have hs : quarter.locations ∪ wide.locations = ([0, 1, 3] : List ℝ).toFinset := by
    ext t
    simp [quarter, twoSite, wide]
  rw [hs, (List.toFinset_sort (· ≤ ·) (by norm_num : ([0, 1, 3] : List ℝ).Nodup)).mpr
    (by norm_num)]
  norm_num [rectangleSum, wide, quarter, twoSite, Clustering.cdf, Finset.filter_insert,
    Finset.filter_singleton]

-- This presentation lists zero as well as one, and even assigns nonzero raw weights off-grid.
-- Despite this, its canonical probability is the point mass at one.
private theorem rightAtom_simplex : rightAtom.toStdSimplex = Convexity.StdSimplex.single 1 := by
  apply Convexity.StdSimplex.ext
  ext t
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;>
    simp [rightAtom, twoSite, Clustering.toStdSimplex, Finsupp.indicator_apply, h0, h1, eq_comm]

-- The median realization actually removes the listed zero jump, not just its contribution to EMD.
example : (medianClustering (fun _ : Fin 1 => rightAtom)).locations = {1} := by
  rw [locations_medianClustering]
  apply Convexity.StdSimplex.support_weights_eq_singleton.mpr
  rw [← rightAtom_simplex, ← Clustering.cdf_eq_iff_toStdSimplex_eq]
  funext x
  rw [cdf_medianClustering]
  rfl

end
