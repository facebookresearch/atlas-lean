/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Gareth Ma

Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted from
`SpherePacking/Basic/SpherePacking.lean` of `thefundamentaltheor3m/Sphere-Packing-Lean` at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made: ported to Lean 4.36 and Mathlib
v4.36.0; restated on the packings, densities and packing constant of
`MathlibExt.Geometry.Spherical.EuclideanPackingDensity` instead of the source's own `SpherePacking`
structure; moved the periodic packings to `MathlibExt.Geometry.SpherePacking.Periodic`; moved the
declarations into the `MathlibExt` namespaces and renamed them accordingly; derived countability
from `MathlibExt.Geometry.EuclideanPacking.centers_countable` and dropped
`finite_centers_inter_ball` in favour of
`MathlibExt.Geometry.EuclideanPacking.finite_centers_inter_closedBall`.
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import MathlibExt.Geometry.Spherical.EuclideanPackingDensity

/-!
# Euclidean sphere packings: scaling and counting centers

This file develops `MathlibExt.Geometry.EuclideanPacking` towards the density computations of
periodic packings and the Cohn–Elkies linear programming bound:

* the occupied region and the covered fraction written as a union of balls and a quotient of
  volumes;
* scaling a packing by a positive factor, which preserves its upper density, so that the
  sphere-packing constant is a supremum over packings of separation one;
* bounds on the number of centers in a ball by volumes of the occupied region.

## References

* `thefundamentaltheor3m/Sphere-Packing-Lean`, `SpherePacking/Basic/SpherePacking.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Module
open scoped ENNReal Pointwise

namespace MathlibExt.Geometry.EuclideanPacking

variable {d : ℕ}

/-- **Separation of distinct centers, on the subtype.** For a Euclidean packing in $\mathbb{R}^d$
with set of centers $C$ and separation $s$, any two distinct elements $x \ne y$ of $C$, taken in the
subtype of centers, satisfy $\operatorname{dist}(x, y) \ge s$. -/
theorem pairwise_separation_le_dist (P : EuclideanPacking d) :
    Pairwise (P.separation ≤ dist · · : P.centers → P.centers → Prop) :=
  fun x y hxy ↦ P.separated x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)

/-- **Centers form a discrete set.** The set of centers of a Euclidean packing in $\mathbb{R}^d$,
with the subspace topology, is discrete. -/
instance instDiscreteTopologyCenters (P : EuclideanPacking d) : DiscreteTopology P.centers :=
  .of_forall_le_dist P.separation_pos P.pairwise_separation_le_dist

/-- **Occupied region as a union over the centers.** For a Euclidean packing in $\mathbb{R}^d$ with
set of centers $C$ and separation $s$, the occupied region is $\bigcup_{x \in C} B(x, s/2)$, where
$B(x, r)$ is the open ball of radius $r$ about $x$. -/
theorem occupiedRegion_eq_iUnion (P : EuclideanPacking d) :
    P.occupiedRegion = ⋃ x : P.centers, ball (x : EuclideanSpace ℝ (Fin d)) (P.separation / 2) := by
  rw [occupiedRegion, Metric.thickening_eq_biUnion_ball, Set.biUnion_eq_iUnion]

/-- **Covered fraction as a quotient of volumes.** For a Euclidean packing in $\mathbb{R}^d$ with
occupied region $O$ and for $R \in \mathbb{R}$, the covered fraction at radius $R$ is
$\operatorname{vol}(O \cap B(0, R)) / \operatorname{vol}(B(0, R))$ in $[0, \infty]$, where $B(0, R)$
is the open ball of radius $R$ about the origin and $\operatorname{vol}$ is Lebesgue measure (with
$0/0 = 0$, so the value is $0$ for $R \le 0$). -/
theorem densityAtRadius_eq (P : EuclideanPacking d) (R : ℝ) :
    P.densityAtRadius R =
      volume (P.occupiedRegion ∩ ball 0 R) / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
  rfl

section Scaling

/-- **Scaling a packing.** For a Euclidean packing $P$ in $\mathbb{R}^d$ with set of centers $C$ and
separation $s$, and for $c > 0$, the Euclidean packing with set of centers $cC = \{c x : x \in C\}$
and separation $c s$. -/
def scale (P : EuclideanPacking d) {c : ℝ} (hc : 0 < c) : EuclideanPacking d where
  centers := c • P.centers
  separation := c * P.separation
  separation_pos := mul_pos hc P.separation_pos
  separated := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (P.separated hx hy fun h ↦ hxy (congrArg (c • ·) h)) hc.le

/-- **Occupied region of a scaled packing.** For a Euclidean packing $P$ in $\mathbb{R}^d$ with
occupied region $O$ and for $c > 0$, the occupied region of $P$ scaled by $c$ is
$cO = \{c x : x \in O\}$. -/
theorem occupiedRegion_scale (P : EuclideanPacking d) {c : ℝ} (hc : 0 < c) :
    (P.scale hc).occupiedRegion = c • P.occupiedRegion := by
  ext
  simp [occupiedRegion_eq_iUnion, scale, Set.smul_set_iUnion, Set.mem_smul_set,
    _root_.smul_ball hc.ne', Real.norm_eq_abs, abs_of_pos hc, mul_div_assoc]

/-- **Covered fraction of a scaled packing.** For a Euclidean packing $P$ in $\mathbb{R}^d$, $c > 0$
and $R \in \mathbb{R}$, the covered fraction of $P$ scaled by $c$ at radius $cR$ equals the covered
fraction of $P$ at radius $R$. -/
theorem densityAtRadius_scale (P : EuclideanPacking d) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    (P.scale hc).densityAtRadius (c * R) = P.densityAtRadius R := by
  have hball : ball (0 : EuclideanSpace ℝ (Fin d)) (c * R) = c • ball 0 R := by
    rw [smul_ball hc.ne' (0 : EuclideanSpace ℝ (Fin d)) R, smul_zero,
      Real.norm_eq_abs, abs_of_pos hc]
  rw [densityAtRadius_eq, occupiedRegion_scale, hball, ← Set.smul_set_inter₀ hc.ne',
    Measure.addHaar_smul_of_nonneg _ hc.le, Measure.addHaar_smul_of_nonneg _ hc.le,
    ENNReal.mul_div_mul_left _ _
      (by simp only [finrank_euclideanSpace, Fintype.card_fin, ne_eq, ENNReal.ofReal_eq_zero,
        not_le]; positivity) ENNReal.ofReal_ne_top, densityAtRadius_eq]

/-- **Covered fraction of a scaled packing, at a fixed radius.** For a Euclidean packing $P$ in
$\mathbb{R}^d$, $c > 0$ and $R \in \mathbb{R}$, the covered fraction of $P$ scaled by $c$ at radius
$R$ equals the covered fraction of $P$ at radius $R/c$. -/
theorem densityAtRadius_scale' (P : EuclideanPacking d) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    (P.scale hc).densityAtRadius R = P.densityAtRadius (R / c) := by
  simpa [mul_div_assoc', hc.ne'] using P.densityAtRadius_scale hc (R / c)

/-- **Scaling preserves the upper density.** For a Euclidean packing $P$ in $\mathbb{R}^d$ and
$c > 0$, the packing $P$ scaled by $c$ has the same upper density as $P$. -/
theorem upperDensity_scale (P : EuclideanPacking d) {c : ℝ} (hc : 0 < c) :
    (P.scale hc).upperDensity = P.upperDensity := by
  simpa [upperDensity, Function.comp_def, map_div_atTop_eq c hc] using
    (limsup_congr (.of_forall (P.densityAtRadius_scale' hc))).trans
      (Filter.limsup_comp (u := P.densityAtRadius) (v := (· / c)) (f := atTop))

end Scaling

section Counting

variable (P : EuclideanPacking d)

/-- **Volume of the balls about the centers in a ball.** Let $P$ be a Euclidean packing in
$\mathbb{R}^d$ with set of centers $C$ and separation $s$, let $R \in \mathbb{R}$, and let
$r' \le s/2$. Then

$$
\operatorname{vol}\Big(\bigcup_{x \in C \cap B(0, R)} B(x, r')\Big)
= \sum_{x \in C \cap B(0, R)} \operatorname{vol}(B(x, r')),
$$

where $B(x, r)$ is the open ball of radius $r$ about $x$ and $\operatorname{vol}$ is Lebesgue
measure. -/
theorem volume_iUnion_balls_eq_tsum (R : ℝ) {r' : ℝ} (hr' : r' ≤ P.separation / 2) :
    volume (⋃ x : ↑(P.centers ∩ ball 0 R), ball (x : EuclideanSpace ℝ (Fin d)) r')
      = ∑' x : ↑(P.centers ∩ ball 0 R), volume (ball (x : EuclideanSpace ℝ (Fin d)) r') :=
  have _ : Countable ↑(P.centers ∩ ball 0 R) :=
    (P.centers_countable.mono Set.inter_subset_left).to_subtype
  measure_iUnion (fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦ ball_disjoint_ball <| by
    linarith [P.separated hx.1 hy.1 (by simpa using h)]) fun _ ↦ measurableSet_ball

/-- **Upper bound on the number of centers in a ball.** Let $P$ be a Euclidean packing in
$\mathbb{R}^d$ with set of centers $C$, separation $s$ and occupied region $O$, and let
$R \in \mathbb{R}$. Then, in $[0, \infty]$,

$$
\#\big(C \cap B(0, R)\big)
\le \frac{\operatorname{vol}(O \cap B(0, R + s/2))}{\operatorname{vol}(B(0, s/2))},
$$

where $\#$ is the cardinality in $\mathbb{N} \cup \{\infty\}$, $B(0, r)$ is the open ball of radius
$r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
theorem encard_centers_inter_ball_le (R : ℝ) :
    (P.centers ∩ ball 0 R).encard ≤ volume (P.occupiedRegion ∩ ball 0 (R + P.separation / 2))
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (P.separation / 2)) := by
  have h : volume _ ≤ volume _ := volume.mono <|
    show ⋃ x ∈ P.centers ∩ ball 0 R, ball x (P.separation / 2) ⊆
        (⋃ x ∈ P.centers, ball x (P.separation / 2)) ∩ ball 0 (R + P.separation / 2) from
      fun x hx => by
        simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_ball, exists_prop, dist_zero_right]
          at hx ⊢
        obtain ⟨y, hy₁, hy₂⟩ := hx
        exact ⟨⟨y, hy₁.1, hy₂⟩, (norm_le_norm_add_norm_sub' x y).trans_lt (by gcongr <;> tauto)⟩
  simp_rw [Set.biUnion_eq_iUnion, P.volume_iUnion_balls_eq_tsum R le_rfl,
    Measure.addHaar_ball_center, ENNReal.tsum_set_const] at h
  rw [occupiedRegion_eq_iUnion]
  rwa [← ENNReal.le_div_iff_mul_le
    (.inl (Metric.measure_ball_pos volume _ (by linarith [P.separation_pos])).ne.symm)
    (.inl MeasureTheory.measure_ball_lt_top.ne)] at h

/-- **Lower bound on the number of centers in a ball.** Let $P$ be a Euclidean packing in
$\mathbb{R}^d$ with set of centers $C$, separation $s$ and occupied region $O$, and let
$R \in \mathbb{R}$. Then, in $[0, \infty]$,

$$
\frac{\operatorname{vol}(O \cap B(0, R - s/2))}{\operatorname{vol}(B(0, s/2))}
\le \#\big(C \cap B(0, R)\big),
$$

where $\#$ is the cardinality in $\mathbb{N} \cup \{\infty\}$, $B(0, r)$ is the open ball of radius
$r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
theorem le_encard_centers_inter_ball (R : ℝ) :
    volume (P.occupiedRegion ∩ ball 0 (R - P.separation / 2))
      / volume (ball (0 : EuclideanSpace ℝ (Fin d)) (P.separation / 2)) ≤
        (P.centers ∩ ball 0 R).encard := by
  have h : volume _ ≤ volume _ := volume.mono <|
    show (⋃ x ∈ P.centers, ball x (P.separation / 2)) ∩ ball 0 (R - P.separation / 2) ⊆
        ⋃ x ∈ P.centers ∩ ball 0 R, ball x (P.separation / 2) from fun x hx => by
      simp only [Set.mem_inter_iff, Set.mem_iUnion, mem_ball, exists_prop, dist_zero_right]
        at hx ⊢
      obtain ⟨⟨y, hy₁, hy₂⟩, hx⟩ := hx
      refine ⟨y, ⟨hy₁, ?_⟩, hy₂⟩
      rw [← sub_add_cancel R (P.separation / 2)]
      exact (norm_le_norm_add_norm_sub x y).trans_lt <| add_lt_add hx
        (by simpa [dist_eq_norm, norm_sub_rev] using hy₂)
  simp_rw [Set.biUnion_eq_iUnion, P.volume_iUnion_balls_eq_tsum _ le_rfl,
    Measure.addHaar_ball_center, ENNReal.tsum_set_const] at h
  rw [occupiedRegion_eq_iUnion]
  exact ENNReal.div_le_of_le_mul h

/-- **Lower bound on the covered fraction by counting centers.** Let $P$ be a Euclidean packing in
$\mathbb{R}^d$ with set of centers $C$ and separation $s$, and let $R \in \mathbb{R}$. Then the
covered fraction $\delta_R(P)$ of $P$ at radius $R$ satisfies, in $[0, \infty]$,

$$
\frac{\#\big(C \cap B(0, R - s/2)\big) \cdot \operatorname{vol}(B(0, s/2))}
{\operatorname{vol}(B(0, R))} \le \delta_R(P),
$$

where $\#$ is the cardinality in $\mathbb{N} \cup \{\infty\}$, $B(0, r)$ is the open ball of radius
$r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
theorem le_densityAtRadius (R : ℝ) :
    (P.centers ∩ ball 0 (R - P.separation / 2)).encard
      * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (P.separation / 2))
        / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ P.densityAtRadius R := by
  rw [densityAtRadius_eq]
  exact ENNReal.div_le_div_right ((ENNReal.le_div_iff_mul_le
    (.inl (Metric.measure_ball_pos volume _ (by linarith [P.separation_pos])).ne.symm)
    (.inl MeasureTheory.measure_ball_lt_top.ne)).1
    (by simpa [sub_add_cancel] using P.encard_centers_inter_ball_le (R - P.separation / 2))) _

/-- **Upper bound on the covered fraction by counting centers.** Let $P$ be a Euclidean packing in
$\mathbb{R}^d$ with set of centers $C$ and separation $s$, and let $R \in \mathbb{R}$. Then the
covered fraction $\delta_R(P)$ of $P$ at radius $R$ satisfies, in $[0, \infty]$,

$$
\delta_R(P) \le \frac{\#\big(C \cap B(0, R + s/2)\big) \cdot \operatorname{vol}(B(0, s/2))}
{\operatorname{vol}(B(0, R))},
$$

where $\#$ is the cardinality in $\mathbb{N} \cup \{\infty\}$, $B(0, r)$ is the open ball of radius
$r$ about the origin and $\operatorname{vol}$ is Lebesgue measure. -/
theorem densityAtRadius_le (R : ℝ) :
    P.densityAtRadius R ≤ (P.centers ∩ ball 0 (R + P.separation / 2)).encard
      * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (P.separation / 2))
        / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  rw [densityAtRadius_eq]
  exact ENNReal.div_le_div_right ((ENNReal.div_le_iff_le_mul
    (.inl (Metric.measure_ball_pos volume _ (by linarith [P.separation_pos])).ne.symm)
    (.inl MeasureTheory.measure_ball_lt_top.ne)).1
    (by simpa [add_sub_cancel_right] using P.le_encard_centers_inter_ball (R + P.separation / 2)))
    _

end Counting

end MathlibExt.Geometry.EuclideanPacking

namespace MathlibExt.Geometry.SpherePacking

/-- **The sphere-packing constant over packings of separation one.** For every $d \in \mathbb{N}$,
the Euclidean sphere-packing constant of $\mathbb{R}^d$, `euclideanPackingDensity d`, equals the
supremum in $[0, \infty]$ of the upper densities of the Euclidean packings in $\mathbb{R}^d$ of
separation $1$. -/
theorem euclideanPackingDensity_eq_iSup_separation_eq_one {d : ℕ} :
    euclideanPackingDensity d =
      ⨆ (P : EuclideanPacking d) (_ : P.separation = 1), P.upperDensity := by
  rw [iSup_subtype', euclideanPackingDensity]
  refine le_antisymm (iSup_le fun P ↦ ?_) (iSup_le fun ⟨P, _⟩ ↦ le_iSup _ P)
  simpa [EuclideanPacking.upperDensity_scale] using
    le_iSup (fun P : { P : EuclideanPacking d // P.separation = 1 } ↦ P.val.upperDensity)
      ⟨P.scale (inv_pos.mpr P.separation_pos), inv_mul_cancel₀ P.separation_pos.ne'⟩

end MathlibExt.Geometry.SpherePacking
