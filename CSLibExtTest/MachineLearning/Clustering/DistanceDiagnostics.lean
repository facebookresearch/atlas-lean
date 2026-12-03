/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Clustering.DistanceDiagnostics
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Neighbor and silhouette diagnostics on finite clouds -/

noncomputable section

open Cslib.MachineLearning.Clustering

-- Two identical rows and a third row five units away. The other copy is a legitimate
-- zero-distance neighbor; the point itself is not.
private def cloud (p : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j => if p = 2 then (if j = 0 then 3 else 4) else 0

private def oneNeighbor : {n : ℕ // 0 < n ∧ n < Fintype.card (Fin 3)} := ⟨1, by decide⟩

private theorem neighbors0 (d : DecidableEq (Fin 3)) :
    @Multiset.erase _ d Finset.univ.val 0 = 1 ::ₘ 2 ::ₘ 0 := by
  rw [Subsingleton.elim d (instDecidableEqFin 3)]
  clear d
  decide

private theorem neighbors2 (d : DecidableEq (Fin 3)) :
    @Multiset.erase _ d Finset.univ.val 2 = 0 ::ₘ 1 ::ₘ 0 := by
  rw [Subsingleton.elim d (instDecidableEqFin 3)]
  clear d
  decide

private theorem dist02 : dist (cloud 0) (cloud 2) = 5 := by
  norm_num [EuclideanSpace.dist_eq, cloud, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_eq_iff_eq_sq]

private theorem density0 : localDensity cloud oneNeighbor 0 = 0 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, oneNeighbor, neighbors0, e, dist02, Multiset.sort_cons]

private theorem density2 : localDensity cloud oneNeighbor 2 = 5 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, oneNeighbor, neighbors2, e, dist_comm (cloud 2), dist02,
    Multiset.sort_cons]

example : localDensity cloud ⟨2, by decide⟩ 0 = 5 / 2 := by
  have e : cloud 1 = cloud 0 := by simp [cloud]
  norm_num [localDensity, neighbors0, e, dist02, Multiset.sort_cons]

example : (2 : Fin 3) ∉ retained cloud oneNeighbor (Set.Iio 5) ∧
    (2 : Fin 3) ∈ retained cloud oneNeighbor (Set.Iic 5) ∧
    (0 : Fin 3) ∈ retained cloud oneNeighbor (Set.Iio 5) := by
  simp [retained, density0, density2]

-- No admissible neighbor count when there is only one row.
example : ¬ ∃ L : ℕ, 0 < L ∧ L < Fintype.card Unit := by simp

private def axes (p : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j => if p = j then 1 else 0

-- Duplicate unit rows in one cluster and a singleton in the other have row scores 1, 1, 0.
-- This distinguishes averaging rows (2/3) from averaging cluster scores (1/2).
private def group3 (p : Fin 3) : Fin 2 := if p = 2 then 1 else 0

private theorem univ3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide

private theorem rowScore3 (p : Fin 3) : rowSilhouette (fun q => axes (group3 q)) group3 p =
    if p = 2 then 0 else 1 := by
  have hd : dist (axes 0) (axes 1) = Real.sqrt 2 := by
    norm_num [axes, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr' := hr.ne'
  fin_cases p <;> norm_num [rowSilhouette, univ3, group3, Finset.filter_insert,
    Finset.filter_singleton, meanDistance, hd, hr, hr', max_eq_right hr.le]

example : meanSilhouette (fun q => axes (group3 q)) group3 = some (2 / 3) := by
  have hc (d : DecidableEq (Fin 2)) : (@Finset.image _ _ d group3 Finset.univ).card = 2 := by
    rw [Subsingleton.elim d (instDecidableEqFin 2)]
    decide
  norm_num [meanSilhouette, hc, Fin.sum_univ_three, rowScore3]

-- On the positive unit circle, distances from (1,0) to the next two profiles are
-- 10/13 and 6/5. The nearest *mean* other-cluster distance is (10/13 + 6/5)/2,
-- not the nearest individual distance 10/13 or the other cluster's distance 6/5.
private def circle5 (p : Fin 5) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j =>
  if p = 0 then (if j = 0 then 1 else 0)
  else if p = 1 ∨ p = 2 then (if j = 0 then 119 / 169 else 120 / 169)
  else (if j = 0 then 7 / 25 else 24 / 25)

private def label5 (p : Fin 5) : Fin 3 := if p < 2 then 0 else if p < 4 then 1 else 2

example : rowSilhouette circle5 label5 0 = 7 / 32 := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  have ha : dist (circle5 0) (circle5 1) = 10 / 13 := by
    norm_num [circle5, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two]
    congr 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]
  have hb : dist (circle5 0) (circle5 3) = 6 / 5 := by
    norm_num [circle5, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two]
    congr 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq]
  have he₂ : circle5 2 = circle5 1 := by norm_num [circle5]
  have he₄ : circle5 4 = circle5 3 := by norm_num [circle5]
  norm_num [rowSilhouette, hu, label5, Finset.filter_insert, Finset.filter_singleton,
    Finset.inf'_insert, meanDistance, he₂, he₄, ha, hb]

-- The silhouette is undefined when all rows share a label, or all are singletons.
example : meanSilhouette axes (fun _ => ()) = none ∧ meanSilhouette axes id = none := by
  norm_num [meanSilhouette, Finset.univ_fin2]

-- Even with distinct occupied labels, coincident points have zero silhouette.
example : rowSilhouette (fun _ : Fin 3 => (0 : ℝ)) group3 0 = 0 := by
  norm_num [rowSilhouette, univ3, group3, Finset.filter_insert, Finset.filter_singleton,
    meanDistance]
