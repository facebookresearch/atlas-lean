/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Ball packings and covered fractions

Common disjointness, open-ball union, and normalization for the closed-ball model in
`MathlibExt.Geometry.SpherePackingDensityFour`, the open unit-ball model in
`WantedExt.Geometry.KeplerConjectureWanted`, and positively separated Euclidean centers.
-/

@[expose] public section

open Metric Set

namespace MathlibExt.Geometry

/-- **Disjoint interiors of congruent packed balls.** For a set of centers in a pseudometric space
and a real radius $r$, the open balls of radius $r$ at distinct centers are pairwise disjoint.
This predicate alone does not require $r>0$. -/
abbrev IsBallPacking {X : Type*} [PseudoMetricSpace X] (C : Set X) (r : ℝ) : Prop :=
  C.PairwiseDisjoint (fun c ↦ ball c r)

/-- **Occupied open balls.** For a set of centers in a pseudometric space and real radius $r$,
this is the union of their open balls of radius $r$. It is empty for an empty center set or
nonpositive radius. -/
def ballPackingRegion {X : Type*} [PseudoMetricSpace X] (C : Set X) (r : ℝ) : Set X :=
  ⋃ c ∈ C, ball c r

/-- **Covered fraction of an observation ball.** Given a set function $m$ taking values in a
type with division, divide $m(U\cap B(p,R))$ by $m(B(p,R))$ for the region $U$ and open ball
$B(p,R)$ in a pseudometric space. Division, including at zero, is that of the codomain of $m$. -/
abbrev coveredBallFraction {X K : Type*} [PseudoMetricSpace X] [Div K] (m : Set X → K)
    (U : Set X) (p : X) (R : ℝ) : K :=
  m (U ∩ ball p R) / m (ball p R)

/-- **Radius and separation in a real normed space.** Open balls of real radius $r$ at distinct
centers are disjoint exactly when every pair of distinct centers has distance at least $2r$. -/
lemma isBallPacking_iff_pairwise_dist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {r : ℝ} : IsBallPacking C r ↔ C.Pairwise (fun x y ↦ r + r ≤ dist x y) := by
  constructor
  · intro h x hx y hy hxy
    by_contra! hdist
    have hhalf : (2 : ℝ)⁻¹ * dist x y < r := by linarith
    have h₁ : midpoint ℝ x y ∈ ball x r := by
      simpa only [mem_ball, dist_midpoint_left, Real.norm_ofNat] using hhalf
    have h₂ : midpoint ℝ x y ∈ ball y r := by
      simpa only [mem_ball, dist_midpoint_right, Real.norm_ofNat] using hhalf
    exact Set.disjoint_left.mp (h hx hy hxy) h₁ h₂
  · intro h x hx y hy hxy
    exact ball_disjoint_ball (h hx hy hxy)

end MathlibExt.Geometry
