/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Angle bound of a Euclidean point set

For a set `A` in Euclidean space `ℝ^d`, its angle bound `∠A` is the least `θ ∈ [0, π]` such that
`∠xyz ≤ θ` for every ordered triple of distinct points `x, y, z ∈ A`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

namespace WantedExt.Geometry.AngleBoundWanted

/-- **Angle bound of a Euclidean point set.** For a set $A$ in Euclidean space $\mathbb{R}^d$
(the definition does not require $A$ to be finite), the angle bound $\angle A$ is the least
$\theta \in [0, \pi]$ such that $\angle xyz \le \theta$ for every ordered triple of distinct
points $x, y, z \in A$, where $\angle xyz$ is the unoriented angle at $y$ between the rays from
$y$ to $x$ and to $z$ (`EuclideanGeometry.angle x y z`).

Source: T. Lim and R. J. McCann, *On the Cardinality of Sets in $\mathbb{R}^d$ Obeying a Slightly
Obtuse Angle Bound*, Definition 1.1, https://arxiv.org/pdf/2007.13871v4#page=1. -/
public def_wanted angleBound {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    {θ : ℝ // 0 ≤ θ ∧ θ ≤ Real.pi ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
        EuclideanGeometry.angle x y z ≤ θ) ∧
      (∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
          EuclideanGeometry.angle x y z ≤ φ) → θ ≤ φ)}

end WantedExt.Geometry.AngleBoundWanted
