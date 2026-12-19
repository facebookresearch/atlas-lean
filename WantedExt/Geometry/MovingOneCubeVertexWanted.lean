/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Moving one cube vertex to make its triangles acute

Given a vertex of a $(d-1)$-dimensional cube in $\mathbb{R}^d$ and $\varepsilon > 0$, a point
within $\varepsilon$ of that vertex forms an acute triangle with every other pair of vertices.
-/

namespace WantedExt.Geometry.MovingOneCubeVertexWanted

open scoped EuclideanGeometry

/-- **Cube vertex sets.** A set $V \subseteq \mathbb{R}^d$ is the vertex set of a
$(d-1)$-dimensional
cube when there are a corner $o \in \mathbb{R}^d$, an orthonormal family
$e : \mathrm{Fin}(d-1) \to \mathbb{R}^d$ of edge directions and a side length $s > 0$ such that
$V = \{o + s\sum_{i \in t} e_i : t \subseteq \mathrm{Fin}(d-1)\}$.

Source: the vertex set of the $(d-1)$-dimensional cube in B. Gerencsér and V. Harangi, *Acute sets
of exponentially optimal size*, arXiv:1709.03411, §2.1. -/
def IsCubeVertexSet (d : ℕ) (V : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (o : EuclideanSpace ℝ (Fin d)) (e : Fin (d - 1) → EuclideanSpace ℝ (Fin d))
    (s : ℝ), Orthonormal ℝ e ∧ 0 < s ∧
    V = {x | ∃ t : Finset (Fin (d - 1)), x = o + s • ∑ i ∈ t, e i}

/-- **Moving one cube vertex to make its triangles acute.** Let $V$ be the vertices of a
$(d-1)$-dimensional cube in $\mathbb{R}^d$, where $d \ge 1$ is an integer. Given $v \in V$ and
$\varepsilon > 0$, there is a point $p \in \mathbb{R}^d$ with
$\lVert p - v \rVert \le \varepsilon$ such that, for every pair of distinct vertices
$y, z \in V \setminus \{v\}$, the triangle with vertices $p, y, z$ has all three angles acute:
$\angle ypz < \pi/2$, $\angle pyz < \pi/2$ and $\angle yzp < \pi/2$, where $\angle xyz$ denotes
the angle at $y$.

Source: B. Gerencsér and V. Harangi, *Acute sets of exponentially optimal size*,
arXiv:1709.03411 (https://arxiv.org/pdf/1709.03411v2#page=2), §2.1, Lemma 3 and its formal
statement on p. 3; published in *Discrete Comput. Geom.* 62 (2019), 775–780. -/
public theorem_wanted acuteMoveOfCubeVertex {d : ℕ} (hd : 1 ≤ d)
    (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsCubeVertexSet d V)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v ∈ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : EuclideanSpace ℝ (Fin d), ‖p - v‖ ≤ ε ∧
      ∀ y ∈ V \ {v}, ∀ z ∈ V \ {v}, y ≠ z →
        (∠ y p z < Real.pi / 2 ∧ ∠ p y z < Real.pi / 2 ∧ ∠ y z p < Real.pi / 2)

end WantedExt.Geometry.MovingOneCubeVertexWanted
