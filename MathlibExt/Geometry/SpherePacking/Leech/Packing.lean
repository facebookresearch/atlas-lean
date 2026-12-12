/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import MathlibExt.Geometry.SpherePacking.Leech.Basic
public import MathlibExt.Geometry.Spherical.KeplerPackingComparison

/-!
# The Leech lattice packing

Distinct points of the Leech lattice `Λ₂₄` (`leechLattice`) are at distance at least `2`, so the
open balls of radius `1` about its points are pairwise disjoint. One such ball has volume
`π¹²/12!`.

## Main results

* `pairwise_two_le_dist`: distinct points of `Λ₂₄` are at distance at least `2`.
* `isPacking_leechLattice`: the open unit balls about the points of `Λ₂₄` are pairwise disjoint.
* `volume_ball_one`: a unit ball in `ℝ²⁴` has volume `π¹²/12!`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 1, §2 and Ch. 4, §11.
* H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, *The sphere packing problem in
  dimension 24*, Ann. of Math. (2) 185 (2017), 1017–1033.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace MathlibExt.Geometry.SpherePacking.Leech

/-- **Separation of $\Lambda_{24}$.** Any two distinct points $x, y$ of the Leech lattice
$\Lambda_{24}$ (`leechLattice`) satisfy $\operatorname{dist}(x, y) \ge 2$. -/
theorem pairwise_two_le_dist :
    (leechLattice : Set (EuclideanSpace ℝ (Fin 24))).Pairwise fun x y => 2 ≤ dist x y := by
  intro x hx y hy hxy
  rw [dist_eq_norm]
  exact two_le_norm (sub_mem hx hy) (sub_ne_zero.2 hxy)

/-- **The Leech lattice packs unit balls.** The open balls of radius $1$ centered at any two
distinct points of the Leech lattice $\Lambda_{24}$ (`leechLattice`) are disjoint. -/
theorem isPacking_leechLattice :
    KeplerPackingComparison.IsPacking (leechLattice : Set (EuclideanSpace ℝ (Fin 24))) :=
  KeplerPackingComparison.isPacking_iff_pairwise_dist_two.2 pairwise_two_le_dist

/-- **Volume of the unit ball in $\mathbb{R}^{24}$.** For every $x$ in the Euclidean space
$\mathbb{R}^{24}$, the open ball of radius $1$ about $x$ has Lebesgue measure $\pi^{12} / 12!$. -/
theorem volume_ball_one (x : EuclideanSpace ℝ (Fin 24)) :
    volume (ball x 1) = ENNReal.ofReal (Real.pi ^ 12 / (Nat.factorial 12 : ℝ)) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 12) (by simp) x 1]
  simp

end MathlibExt.Geometry.SpherePacking.Leech
