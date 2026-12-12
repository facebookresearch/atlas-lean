/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Finite rectangular covers inside an open neighbourhood

Take a partition of a large box into cells of small diameter and retain just the cells whose
closures meet the compact set. Working first with half-open cells also keeps track of volumes
along shared faces.
-/

public section

open Set Metric MeasureTheory BoxIntegral
open scoped ENNReal

namespace CompactBoxCover

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

private theorem exists_bounding_box {K : Set E} (hK : IsCompact K) : ∃ I : Box (Fin n), K ⊆ I := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R := |C| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨⟨fun _ => -R, fun _ => R, fun _ => by linarith⟩, ?_⟩
  intro x hx i
  have h := (norm_le_pi_norm x i).trans (hC x hx)
  rw [Real.norm_eq_abs, abs_le] at h
  change -R < x i ∧ x i ≤ R
  dsimp [R]; constructor <;> linarith [le_abs_self C, h.1, h.2]

/-- **A fine rectangular prepartition covering a compact set in an open neighbourhood.**
Given a compact set $K$ in a finite real coordinate space, an open neighbourhood $U$ of $K$ and
$\eta>0$, there is a nondegenerate enclosing box and a finite family of its half-open subboxes
with disjoint cells covering $K$. The closure of each selected cell meets $K$, lies in $U$, and
has diameter less than $\eta$ in the maximum-coordinate norm. The half-open convention omits
the lower face in every coordinate.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.2, p. 137. The book asks for a closed-rectangle cover of a compact Jordan
measurable set with disjoint interiors. The fine half-open cover for any compact set is derived
here. -/
theorem exists_fine_prepartition {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {η : ℝ} (hη : 0 < η) : ∃ (I : Box (Fin n)) (π : Prepartition I), K ⊆ π.iUnion ∧
      ∀ J ∈ π, (Box.Icc J ∩ K).Nonempty ∧ Box.Icc J ⊆ U ∧ diam (Box.Icc J) < η := by
  classical
  obtain ⟨I, hI⟩ := exists_bounding_box hK
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let d := min η r / 4
  have hd : 0 < d := div_pos (lt_min hη hr) (by norm_num)
  obtain ⟨π, hπ, -, hδ, -⟩ := I.exists_taggedPartition_isHenstock_isSubordinate_homothetic
    (fun _ => ⟨d, hd⟩)
  let Q := π.toPrepartition.filter (fun J => (Box.Icc J ∩ K).Nonempty)
  refine ⟨I, Q, ?_, ?_⟩
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := hπ x (hI hx)
    exact Q.mem_iUnion.mpr ⟨J, (π.toPrepartition.mem_filter).mpr
      ⟨hJ, x, Box.coe_subset_Icc hxJ, hx⟩, hxJ⟩
  · intro J hJ
    obtain ⟨hπJ, x, hxJ, hxK⟩ := π.toPrepartition.mem_filter.mp hJ
    have H : diam (Box.Icc J) ≤ 2 * d := hδ.diam_le hπJ
    refine ⟨⟨x, hxJ, hxK⟩, fun y hy => hsub (mem_cthickening_of_dist_le y x r K hxK ?_), ?_⟩
    · have h := dist_le_diam_of_mem J.isCompact_Icc.isBounded hy hxJ
      dsimp [d] at H; linarith [min_le_right η r]
    · dsimp [d] at H; linarith [min_le_left η r]

private theorem interior_subset (J : Box (Fin n)) : interior (Box.Icc J) ⊆ J := by
  rw [Box.Icc_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Icc]
  exact fun _ hx i => Ioo_subset_Ioc_self (hx i (mem_univ i))

/-- **Closed rectangles with disjoint interiors covering a compact Jordan measurable set.**
Let $U\subseteq\mathbb R^n$ be open and let $K\subseteq U$ be compact. Finitely many closed
rectangles with nondegenerate sides cover $K$, all lie inside $U$, and the interiors of distinct
rectangles in the family are disjoint. In particular no regularity of the boundary of $K$ is
needed.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.2, p. 137. The source also assumes Jordan measurability of $K$; omitting that
hypothesis and choosing nondegenerate rectangles is derived here. -/
theorem exists_closed_rectangle_cover {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ s : Finset (Box (Fin n)), K ⊆ ⋃ J ∈ s, Box.Icc J ∧
      (∀ J ∈ s, Box.Icc J ⊆ U) ∧ (s : Set (Box (Fin n))).Pairwise
        (fun A B => Disjoint (interior (Box.Icc A)) (interior (Box.Icc B))) := by
  obtain ⟨I, π, h, hπ⟩ := exists_fine_prepartition hK hU hKU zero_lt_one
  refine ⟨π.boxes, ?_, fun J hJ => (hπ J hJ).2.1, ?_⟩
  · intro x hx
    obtain ⟨J, hJ, hxJ⟩ := π.mem_iUnion.mp (h hx)
    exact mem_iUnion₂.mpr ⟨J, hJ, Box.coe_subset_Icc hxJ⟩
  · intro A hA B hB hAB
    exact (π.disjoint_coe_of_mem hA hB hAB).mono (interior_subset A) (interior_subset B)

/-- **Compact sets approximated from outside by the summed volumes of rectangles.**
Let $K\subseteq U\subseteq\mathbb R^n$ with $K$ compact and $U$ open. For each extended
nonnegative real bound $r$ strictly greater than the Lebesgue volume of $K$, a finite family
of closed nondegenerate rectangles covers $K$ inside $U$ with the sum of their individual
volumes strictly less than $r$. The underlying half-open cells are pairwise disjoint.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.2, p. 137, and §10.3, Proposition 10.3.7, p. 112. The prescribed volume bound
for compact sets of arbitrary measure and restriction to a given open neighbourhood are derived
here. -/
theorem exists_prepartition_volume_lt {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {r : ℝ≥0∞} (hr : volume K < r) : ∃ (I : Box (Fin n)) (π : Prepartition I),
      K ⊆ π.iUnion ∧ (∀ J ∈ π, Box.Icc J ⊆ U) ∧ (∑ J ∈ π.boxes, volume (Box.Icc J)) < r := by
  obtain ⟨V, hKV, hV, hVr⟩ := K.exists_isOpen_lt_of_lt (μ := volume) r hr
  obtain ⟨I, π, hKπ, hπ⟩ := exists_fine_prepartition hK (hU.inter hV) (subset_inter hKU hKV)
    zero_lt_one
  refine ⟨I, π, hKπ, fun J hJ x hx => ((hπ J hJ).2.1 hx).1, ?_⟩
  have hπV : π.iUnion ⊆ V := by
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := π.mem_iUnion.mp hx
    exact ((hπ J hJ).2.1 (Box.coe_subset_Icc hxJ)).2
  calc
    ∑ J ∈ π.boxes, volume (Box.Icc J) = ∑ J ∈ π.boxes, volume (J : Set E) := by
      apply Finset.sum_congr rfl; exact fun J _ => measure_congr J.coe_ae_eq_Icc.symm
    _ = volume π.iUnion := by
      rw [π.iUnion_def]
      exact (measure_biUnion_finset π.pairwiseDisjoint (fun J _ => J.measurableSet_coe)).symm
    _ < r := (measure_mono hπV).trans_lt hVr

end CompactBoxCover
