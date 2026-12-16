/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Linarith

/-!
# Dugundji's extension theorem

The extension takes values in the ordinary convex hull. On the complement of the closed set,
we use a partition of unity to select from the convex hull of nearby sample values. As a point
approaches the closed set, all its eligible samples approach the same boundary point.

Reference: J. Dugundji, [*An extension of Tietze's theorem*](https://doi.org/10.2140/pjm.1951.1.353)
(Pacific Journal of Mathematics **1** (1951)), Theorem 4.1 and §§4.2–4.3, pp. 357–359.
-/

open Set Filter Metric
open scoped Topology

namespace ContinuousMap

/-- On the complement one can continuously average only values sampled at points closer
than twice the distance to the closed set. The strict inequality persists locally, so a single
sample supplies the local constant selection at each point. -/
private theorem exists_nearby_selection {X E : Type*} [MetricSpace X] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) (f : C(s, E)) :
    ∃ u : C(↥sᶜ, E), ∀ y : ↥sᶜ,
      u y ∈ convexHull ℝ (f '' {b : s | dist (y : X) b < 2 * infDist (y : X) s}) := by
  apply exists_continuous_forall_mem_convex_of_local_const fun _ ↦ convex_convexHull ℝ _
  intro z
  have hpos : 0 < infDist (z : X) s := (hs.notMem_iff_infDist_pos hne).1 z.property
  obtain ⟨b, hb, hdist⟩ := (infDist_lt_iff hne).1
    (show infDist (z : X) s < 2 * infDist (z : X) s by linarith)
  refine ⟨f ⟨b, hb⟩, ?_⟩
  have ho : IsOpen {w : X | dist w b < 2 * infDist w s} :=
    isOpen_lt (continuous_id.dist continuous_const) (continuous_const.mul (continuous_infDist_pt s))
  filter_upwards [(ho.preimage continuous_subtype_val).mem_nhds (x := z) hdist] with y hy
  exact subset_convexHull ℝ _ ⟨⟨b, hb⟩, hy, rfl⟩

/-- At a point `y` off the closed set, each eligible sample is within `3 * dist y a` of any
point `a` of the set. Thus a convex neighborhood controls their entire hull. -/
private theorem continuousAt_of_nearby_hull {X E : Type*} [MetricSpace X] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [LocallyConvexSpace ℝ E] {s : Set X}
    (f : C(s, E)) (g : X → E) (hgs : ∀ b : s, g b = f b)
    (hgc : ∀ y ∉ s, g y ∈ convexHull ℝ (f '' {b : s | dist y b < 2 * infDist y s}))
    (a : s) : ContinuousAt g (a : X) := by
  change Tendsto g (𝓝 (a : X)) (𝓝 (g a))
  rw [hgs a, (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (f a)).tendsto_right_iff]
  intro V hV
  have hnear : ∀ᶠ b in 𝓝 a, f b ∈ V := (f.continuousAt a).tendsto hV.1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine Metric.eventually_nhds_iff.mpr ⟨δ / 3, by linarith, ?_⟩
  intro y hy
  by_cases hys : y ∈ s
  · rw [show g y = f ⟨y, hys⟩ from hgs ⟨y, hys⟩]
    exact hball (y := ⟨y, hys⟩) (show dist y a < δ by linarith)
  · apply convexHull_min _ hV.2 (hgc y hys)
    rintro _ ⟨b, hb, rfl⟩
    apply hball (y := b)
    change dist (b : X) a < δ
    change dist y (b : X) < 2 * infDist y s at hb
    linarith [dist_triangle_left (b : X) (a : X) y, infDist_le_dist_of_mem (x := y) a.property]

/-- **Dugundji's extension theorem.** A continuous map on a nonempty closed subset of a
metrizable space extends continuously to the whole space, with image in the ordinary real
convex hull of its original image. The locally convex target need not be normed, complete,
or Hausdorff.

Source: J. Dugundji, *An extension of Tietze's theorem*, Theorem 4.1, pp. 357–358. -/
public theorem exists_extension_range_subset_convexHull {X E : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {s : Set X} (f : C(s, E)) (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ g : C(X, E), g.restrict s = f ∧ range g ⊆ convexHull ℝ (range f) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨u, hu⟩ := exists_nearby_selection hs hne f
  let g (x : X) := if hx : x ∈ s then f ⟨x, hx⟩ else u ⟨x, hx⟩
  have hgs (b : s) : g b = f b := dite_eq_left b.property
  have hgu (z : ↥sᶜ) : g z = u z := dite_eq_right z.property
  have hgc (y : X) (hy : y ∉ s) :
      g y ∈ convexHull ℝ (f '' {b : s | dist y b < 2 * infDist y s}) :=
    hgu ⟨y, hy⟩ ▸ hu ⟨y, hy⟩
  have hcont : ContinuousOn g sᶜ := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (show sᶜ.domRestrict g = u from funext hgu) ▸ u.continuous
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩, ContinuousMap.ext hgs, ?_⟩
  · by_cases hx : x ∈ s
    · exact continuousAt_of_nearby_hull f g hgs hgc ⟨x, hx⟩
    · exact hcont.continuousAt (hs.isOpen_compl.mem_nhds hx)
  · rintro _ ⟨x, rfl⟩
    change g x ∈ convexHull ℝ (range f)
    by_cases hx : x ∈ s
    · rw [show g x = f ⟨x, hx⟩ from hgs ⟨x, hx⟩]
      exact subset_convexHull ℝ _ (mem_range_self (⟨x, hx⟩ : s))
    · exact convexHull_mono (image_subset_range ..) (hgc x hx)

end ContinuousMap
