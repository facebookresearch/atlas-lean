/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Complete, locally compact geodesic spaces are proper

A pseudometric space is proper when all its closed balls are compact. A proper space is complete
and locally compact; this file proves the converse for geodesic spaces, in the sense of
`Metric.IsGeodesicSpace` (any two points are joined by a segment `γ : ℝ → X` that is an isometry
on `[0, dist x y]`). This is the case of geodesic spaces of the Hopf–Rinow–Cohn-Vossen theorem,
which for length spaces also produces the geodesics.

* `Metric.IsGeodesicSpace.isCompact_closedBall`: in a complete geodesic space in which every point
  is the center of a compact closed ball of positive radius, every closed ball is compact.
* `Metric.IsGeodesicSpace.properSpace`: a complete, (weakly) locally compact geodesic space is
  proper.
* `Metric.IsGeodesicSpace.properSpace_iff` and `properSpace_iff_weaklyLocallyCompactSpace`: a
  complete geodesic space is proper if and only if it is locally compact, if and only if it is
  weakly locally compact.

The proof fixes a center `x` and considers the radii `r ≥ 0` for which the closed ball of radius
`r` around `x` is compact. If they were bounded above, with supremum `R > 0`, then:

* the closed ball of radius `R` would be totally bounded, hence compact, since along geodesic
  segments from `x` each of its points is within `ε` of the compact ball of radius `R - ε`;
* covering it by finitely many open balls `ball y (r y / 2)` with `closedBall y (r y)` compact,
  and following geodesic segments from `x` again, the closed ball of radius `R + δ` would lie in
  the union of the compact balls `closedBall y (r y)`, for `δ` the least of the `r y / 2`.

The second point contradicts the definition of `R`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Graduate Texts in Mathematics
  149, Springer, 2006, Chapter 8, §8.5 (used there for metric `(X, G)`-manifolds).
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer, 1999, Chapter I.3 (the Hopf–Rinow theorem for
  length spaces).
* D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, American Mathematical Society, 2001, Chapter 2 (length spaces).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

namespace IsGeodesicSpace

/-- In a geodesic space, for `0 ≤ r ≤ s`, every point of the closed ball of radius `s` around `x`
lies within `s - r` of a point of the closed ball of radius `r` around `x`. -/
private theorem exists_mem_closedBall_dist_le (hX : IsGeodesicSpace X) {x z : X} {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hz : z ∈ closedBall x s) :
    ∃ w ∈ closedBall x r, dist z w ≤ s - r := by
  by_cases hzr : dist z x ≤ r
  · exact ⟨z, hzr, by rw [dist_self, sub_nonneg]; exact hrs⟩
  · rw [not_le] at hzr
    obtain ⟨w, hxw, hwz⟩ := hX.exists_dist_eq_dist_eq x z hr (by rw [dist_comm]; exact hzr.le)
    refine ⟨w, by rw [mem_closedBall, dist_comm, hxw], ?_⟩
    rw [dist_comm, hwz, dist_comm]
    exact sub_le_sub_right (mem_closedBall.1 hz) r

/-- In a geodesic space in which every point is the center of a compact closed ball of positive
radius, a compact closed ball of radius `R ≥ 0` is contained in a compact closed ball of larger
radius with the same center. -/
private theorem exists_isCompact_closedBall_add (hX : IsGeodesicSpace X)
    (hloc : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (x : X) {R : ℝ} (hR : 0 ≤ R)
    (hK : IsCompact (closedBall x R)) :
    ∃ δ, 0 < δ ∧ IsCompact (closedBall x (R + δ)) := by
  choose ρ hρ hρK using hloc
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (ρ y / 2))
    fun y _ ↦ ball_mem_nhds y (half_pos (hρ y))
  have hne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcover (mem_closedBall_self hR))
    exact ⟨y, hy⟩
  set δ := t.inf' hne fun y ↦ ρ y / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun y _ ↦ half_pos (hρ y)
  refine ⟨δ, hδ, (t.isCompact_biUnion fun y _ ↦ hρK y).of_isClosed_subset isClosed_closedBall
    fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hzw⟩ := hX.exists_mem_closedBall_dist_le hR (by linarith) hz
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hcover hw)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [mem_ball] at hwy
  rw [mem_closedBall]
  have hδy : δ ≤ ρ y / 2 := Finset.inf'_le _ hy
  linarith [dist_triangle z w y]

variable [CompleteSpace X]

/-- In a complete geodesic space, if the closed balls of every radius `r < R` around `x` are
compact, where `0 < R`, then so is the closed ball of radius `R`. -/
private theorem isCompact_closedBall_of_forall_lt (hX : IsGeodesicSpace X) (x : X) {R : ℝ}
    (hR : 0 < R) (h : ∀ r, 0 ≤ r → r < R → IsCompact (closedBall x r)) :
    IsCompact (closedBall x R) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedBall
  rw [totallyBounded_iff]
  intro ε hε
  set r := max 0 (R - ε / 2)
  have hr : 0 ≤ r := le_max_left _ _
  have hrR : r < R := max_lt hR (by linarith)
  obtain ⟨t, ht, hcover⟩ := totallyBounded_iff.1 (h r hr hrR).totallyBounded (ε / 2) (by linarith)
  refine ⟨t, ht, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hzw⟩ := hX.exists_mem_closedBall_dist_le hr hrR.le hz
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hcover hw)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [mem_ball] at hwy ⊢
  have : R - r ≤ ε / 2 := by
    have := le_max_right 0 (R - ε / 2)
    linarith
  linarith [dist_triangle z w y]

/-- In a complete geodesic space in which every point is the center of a compact closed ball of
positive radius, every closed ball is compact. -/
theorem isCompact_closedBall (hX : IsGeodesicSpace X)
    (hloc : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (x : X) (r : ℝ) :
    IsCompact (closedBall x r) := by
  set S := {s : ℝ | 0 ≤ s ∧ IsCompact (closedBall x s)}
  obtain ⟨r₀, hr₀, hr₀K⟩ := hloc x
  have hS : S.Nonempty := ⟨r₀, hr₀.le, hr₀K⟩
  have hunb : ¬ BddAbove S := by
    intro hbdd
    set R := sSup S
    have hR : 0 < R := hr₀.trans_le (le_csSup hbdd ⟨hr₀.le, hr₀K⟩)
    have hlt (s : ℝ) (hs : 0 ≤ s) (hsR : s < R) : IsCompact (closedBall x s) := by
      obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hS hsR
      exact hs'.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hss'.le)
    obtain ⟨δ, hδ, hδK⟩ := hX.exists_isCompact_closedBall_add hloc x hR.le
      (hX.isCompact_closedBall_of_forall_lt x hR hlt)
    have := le_csSup hbdd ⟨by linarith, hδK⟩
    linarith
  obtain ⟨s, hs, hrs⟩ := not_bddAbove_iff.1 hunb r
  exact hs.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs.le)

/-- **Complete, locally compact geodesic spaces are proper.** A complete geodesic space in which
every point has a compact neighborhood is proper. -/
theorem properSpace [WeaklyLocallyCompactSpace X] (hX : IsGeodesicSpace X) : ProperSpace X :=
  ⟨hX.isCompact_closedBall exists_isCompact_closedBall⟩

/-- A complete geodesic space is proper if and only if it is locally compact. -/
theorem properSpace_iff (hX : IsGeodesicSpace X) : ProperSpace X ↔ LocallyCompactSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ hX.properSpace⟩

/-- A complete geodesic space is proper if and only if it is weakly locally compact. -/
theorem properSpace_iff_weaklyLocallyCompactSpace (hX : IsGeodesicSpace X) :
    ProperSpace X ↔ WeaklyLocallyCompactSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ hX.properSpace⟩

end IsGeodesicSpace

end Metric
