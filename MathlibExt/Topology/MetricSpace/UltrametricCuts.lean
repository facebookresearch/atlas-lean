/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SingleLinkage
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Compatible ultrametrics from separating cuts

A cut has gap at least `r` if every crossing pair has cost at least `r`. Single linkage
turns the existence of such a cut into a non-strict lower bound, even on an infinite set.
This gives two different tests for fitting an ultrametric to bounds on a topological space:
separate each pair to the requested extent, and separate each point from the exterior of
each of its neighborhoods by some positive gap.
-/

public section

namespace MathlibExt.Topology.MetricSpace

open MathlibExt.Topology.TDA
open scoped _root_.Topology

variable {X : Type*} {U : X → X → ℝ}

private theorem ball_gap (hU : ∀ a b, 0 ≤ U a b) (x : X) (r : ℝ) :
    ∀ a ∈ {z | slDist U x z < r}, ∀ b ∉ {z | slDist U x z < r}, r ≤ U a b := by
  intro a ha b hb
  change slDist U x a < r at ha
  change ¬slDist U x b < r at hb
  exact le_of_not_gt fun h => hb ((slDist_le_max U x a b).trans_lt
    (max_lt ha ((slDist_le (hU a b)).trans_lt h)))

/-- For nonnegative symmetric costs `U` on any set, the single-linkage distance from `x`
to `y` is at least a positive number `r` exactly when a cut separating `x` from `y` has
all crossing costs at least `r`. No minimum over chains is required. -/
theorem le_slDist_iff_cut (hU : ∀ a b, 0 ≤ U a b) (hs : ∀ a b, U a b = U b a)
    (x y : X) {r : ℝ} (hr : 0 < r) :
    r ≤ slDist U x y ↔ ∃ S : Set X, x ∈ S ∧ y ∉ S ∧ ∀ a ∈ S, ∀ b ∉ S, r ≤ U a b := by
  constructor
  · intro h
    exact ⟨{z | slDist U x z < r}, (slDist_self U x).trans_lt hr, not_lt.mpr h,
      ball_gap hU x r⟩
  · rintro ⟨S, hx, hy, hgap⟩
    refine le_csInf (slDist_set_nonempty U x y) ?_
    rintro t ⟨_, ht⟩
    by_contra! htr
    have same (a b : X) (hab : U a b ≤ t) (ha : a ∈ S) : b ∈ S := by
      by_contra hb
      exact (hgap a ha b hb).not_gt (hab.trans_lt htr)
    let R (a b : X) := a ∈ S ↔ b ∈ S
    have hR : Equivalence R := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩
    have := hR.isEquiv
    have hxy : R x y := Relation.EqvGen.eqvGen_le (r' := R)
      (fun a b h => ⟨same a b h, same b a ((hs b a).trans_le h)⟩) x y ht
    exact hy (hxy.mp hx)

/-- Let `U` be a nonnegative symmetric cost on a T₁ space, with `U x y` tending to zero
as `y` tends to `x` for every `x`. For arbitrary lower bounds `L`, there is an ultrametric
inducing the given topology between `L` and `U` exactly when both cut conditions hold:
each positive demand `L x y` has a separating cut of at least that gap, and inside each
open neighborhood of each point there is a cut containing the point with positive gap.
All gaps are measured using `U`. -/
theorem exists_compatible_ultrametric_iff [τ : TopologicalSpace X] [T1Space X]
    (hU : ∀ a b, 0 ≤ U a b) (hs : ∀ a b, U a b = U b a)
    (hsmall : ∀ x, ∀ ε > 0, {y | U x y < ε} ∈ 𝓝 x) (L : X → X → ℝ) :
    (∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = τ ∧
      @IsUltrametricDist X m.toDist ∧ ∀ x y, L x y ≤ m.dist x y ∧ m.dist x y ≤ U x y) ↔
    (∀ x y, 0 < L x y → ∃ S : Set X, x ∈ S ∧ y ∉ S ∧ ∀ a ∈ S, ∀ b ∉ S, L x y ≤ U a b) ∧
    (∀ x, ∀ O : Set X, IsOpen O → x ∈ O → ∃ S : Set X, x ∈ S ∧ S ⊆ O ∧
      ∃ r > 0, ∀ a ∈ S, ∀ b ∉ S, r ≤ U a b) := by
  constructor
  · rintro ⟨m, ht, hu, hb⟩
    have hle : ∀ x y, m.dist x y ≤ slDist U x y :=
      le_slDist (u := m.dist) (fun a b => (hb a b).2) m.dist_self m.dist_comm
        (@IsUltrametricDist.dist_triangle_max X m.toDist hu)
    constructor
    · intro x y h
      exact (le_slDist_iff_cut hU hs x y h).mp ((hb x y).1.trans (hle x y))
    · intro x O hO hx
      have ho : @IsOpen X m.toUniformSpace.toTopologicalSpace O := by rw [ht]; exact hO
      obtain ⟨r, hr, hsub⟩ := (@Metric.isOpen_iff X m.toPseudoMetricSpace O).mp ho x hx
      refine ⟨{z | slDist U x z < r}, (slDist_self U x).trans_lt hr, ?_, r, hr, ball_gap hU x r⟩
      intro y hy
      apply hsub
      change m.dist y x < r
      rw [m.dist_comm]
      exact (hle x y).trans_lt hy
  · rintro ⟨hp, hb⟩
    have basic (O : Set X) : IsOpen O ↔
        ∀ x ∈ O, ∃ r > 0, ∀ y, slDist U x y < r → y ∈ O := by
      constructor
      · intro ho x hx
        obtain ⟨S, hxS, hsub, r, hr, hgap⟩ := hb x O ho hx
        refine ⟨r, hr, fun y hy => hsub ?_⟩
        by_contra hn
        exact (not_le.mpr hy) ((le_slDist_iff_cut hU hs x y hr).mpr ⟨S, hxS, hn, hgap⟩)
      · intro h
        apply isOpen_iff_mem_nhds.mpr
        intro x hx
        obtain ⟨r, hr, hh⟩ := h x hx
        exact Filter.mem_of_superset (hsmall x r hr) (fun y hy => hh y
          ((slDist_le (hU x y)).trans_lt hy))
    have sep (x y : X) (h : slDist U x y = 0) : x = y := by
      by_contra hne
      obtain ⟨r, hr, hsub⟩ := (basic {y}ᶜ).mp isOpen_compl_singleton x hne
      exact hsub y (h.trans_lt hr) rfl
    have tri (x y z : X) : slDist U x z ≤ slDist U x y + slDist U y z :=
      (slDist_le_max U x y z).trans
        (max_le_add_of_nonneg (slDist_nonneg U x y) (slDist_nonneg U y z))
    let m := MetricSpace.ofDistTopology (slDist U) (slDist_self U) (slDist_comm U) tri basic sep
    refine ⟨m, rfl, @IsUltrametricDist.mk X m.toDist (slDist_le_max U),
      fun x y => ⟨?_, slDist_le (hU x y)⟩⟩
    rcases le_or_gt (L x y) 0 with h | h
    · exact h.trans (slDist_nonneg U x y)
    · exact (le_slDist_iff_cut hU hs x y h).mpr (hp x y h)

end MathlibExt.Topology.MetricSpace
