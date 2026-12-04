/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

import Mathlib.Topology.MetricSpace.Basic

/-!
# Compatibility of self-maps on metric spaces

We define compatibility and type K compatibility for pairs of self-maps on a metric space.
Either notion implies weak compatibility, which means that the maps commute at every point
where their values agree. On a metric space with discrete uniformity all three notions
are equivalent.

The two sequential definitions and their equivalence in the discrete uniformity are adapted from
this repository's formalization of Laurence Boxer's paper *Remarks on Fixed Point Assertions in
Digital Topology, 6* (arXiv:2212.09960v3, Definitions 5.1 and 5.2 and Proposition 5.4),
`FormalizedPapers/Topology/Boxer2022/DigitalCompatibleMaps/Main.lean`.
The legacy Lean producer is unknown.
-/

public section

open Filter
open scoped Topology

namespace Function

/-- Two self-maps are weakly compatible if they commute at every point where their values agree. -/
@[expose] def WeaklyCompatible {X : Type*} (S T : X → X) : Prop :=
  ∀ a : X, S a = T a → S (T a) = T (S a)

/-- Two self-maps `S` and `T` of a metric space are compatible if, for every sequence `x` such
that `S (x n)` and `T (x n)` tend to a common limit, the distance between `S (T (x n))`
and `T (S (x n))` tends to zero. -/
@[expose] def CompatibleMaps {X : Type*} [MetricSpace X] (S T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X),
    Tendsto (fun n ↦ S (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ dist (S (T (x n))) (T (S (x n)))) atTop (𝓝 0)

/-- Two self-maps `S` and `T` of a metric space are compatible of type K if, for every sequence
`x` such that `S (x n)` and `T (x n)` tend to a common limit `t`, the distances from
`S (S (x n))` to `T t` and from `T (T (x n))` to `S t` both tend to zero. -/
@[expose] def CompatibleMapsOfTypeK {X : Type*} [MetricSpace X] (S T : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X),
    Tendsto (fun n ↦ S (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ dist (S (S (x n))) (T t)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (T (T (x n))) (S t)) atTop (𝓝 0)

/-- Compatible self-maps of a metric space are weakly compatible. -/
theorem CompatibleMaps.weaklyCompatible {X : Type*} [MetricSpace X] {S T : X → X}
    (h : CompatibleMaps S T) : WeaklyCompatible S T := by
  intro a ha
  have hT : Tendsto (fun _ : ℕ ↦ T a) atTop (𝓝 (S a)) := by
    rw [ha]
    exact tendsto_const_nhds
  have hlim := h (fun _ ↦ a) (S a) tendsto_const_nhds hT
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Self-maps of a metric space that are compatible of type K are weakly compatible. -/
theorem CompatibleMapsOfTypeK.weaklyCompatible {X : Type*} [MetricSpace X] {S T : X → X}
    (h : CompatibleMapsOfTypeK S T) : WeaklyCompatible S T := by
  intro a ha
  have hT : Tendsto (fun _ : ℕ ↦ T a) atTop (𝓝 (S a)) := by
    rw [ha]
    exact tendsto_const_nhds
  have hlim := (h (fun _ ↦ a) (S a) tendsto_const_nhds hT).1
  have heq := dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)
  simpa only [ha] using heq

private theorem WeaklyCompatible.eq_at_common_value {X : Type*} {S T : X → X}
    (h : WeaklyCompatible S T) {x : ℕ → X} {t : X}
    (he : ∀ᶠ n in atTop, S (x n) = t ∧ T (x n) = t) : S t = T t := by
  obtain ⟨n, hnS, hnT⟩ := he.exists
  simpa only [hnS, hnT] using h (x n) (hnS.trans hnT.symm)

/-- On a metric space with discrete uniformity, compatibility is equivalent to
weak compatibility. -/
theorem compatibleMaps_iff_weaklyCompatible {X : Type*} [MetricSpace X] [DiscreteUniformity X]
    (S T : X → X) : CompatibleMaps S T ↔ WeaklyCompatible S T := by
  refine ⟨CompatibleMaps.weaklyCompatible, fun h x t hS hT ↦ ?_⟩
  rw [nhds_discrete, tendsto_pure] at hS hT
  have he := hS.and hT
  have ht := h.eq_at_common_value he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with n hn
  simp [hn.1, hn.2, ht]

/-- On a metric space with discrete uniformity, type K compatibility is equivalent to
weak compatibility. -/
theorem compatibleMapsOfTypeK_iff_weaklyCompatible {X : Type*} [MetricSpace X]
    [DiscreteUniformity X] (S T : X → X) : CompatibleMapsOfTypeK S T ↔ WeaklyCompatible S T := by
  refine ⟨CompatibleMapsOfTypeK.weaklyCompatible, fun h x t hS hT ↦ ?_⟩
  rw [nhds_discrete, tendsto_pure] at hS hT
  have ht := h.eq_at_common_value (hS.and hT)
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS] with n hn
    simp [hn, ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT] with n hn
    simp [hn, ht]

/-- On a metric space with discrete uniformity, type K compatibility is equivalent to
compatibility. -/
theorem compatibleMapsOfTypeK_iff_compatibleMaps {X : Type*} [MetricSpace X] [DiscreteUniformity X]
    (S T : X → X) : CompatibleMapsOfTypeK S T ↔ CompatibleMaps S T :=
  (compatibleMapsOfTypeK_iff_weaklyCompatible S T).trans
    (compatibleMaps_iff_weaklyCompatible S T).symm

end Function
