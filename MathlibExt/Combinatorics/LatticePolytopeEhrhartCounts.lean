/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import MathlibExt.Combinatorics.Enumerative.OrdinaryEhrhartCount

/-!
# Lattice polytopes and polynomials counting their lattice points

The lattice polytope spanned by a finite set of points of $\mathbb{Z}^d$ is its convex hull in
$\mathbb{R}^d$. This file defines lattice polytopes, full-dimensional subsets of $\mathbb{R}^d$,
and the complex polynomials $E$ with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$.
-/

namespace MetaMathlibExt

@[expose] public noncomputable section

/-- **Lattice points as real points.** A lattice point $x = (x_1, \dots, x_d) \in \mathbb{Z}^d$
is regarded as the point of $\mathbb{R}^d$ with the same coordinates $x_1, \dots, x_d$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of a lattice polytope.
-/
public def latticePointToReal {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => x i

/-- **Lattice polytopes.** The lattice polytope spanned by a finite set $V \subseteq \mathbb{Z}^d$
is the convex hull in $\mathbb{R}^d$ of the points of $V$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of a lattice polytope.
-/
public def latticePolytope {d : ℕ} (vertices : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (latticePointToReal '' (vertices : Set (Fin d → ℤ)))

/-- **Full-dimensional sets.** A subset $P$ of $\mathbb{R}^d$ is full-dimensional when it is
nonempty and the direction of its affine span is all of $\mathbb{R}^d$ (equivalently, the affine
span of $P$ is $\mathbb{R}^d$).

Nonemptiness matters only for $d = 0$: the empty subset of $\mathbb{R}^0$ has an affine span
whose direction $\{0\}$ is all of $\mathbb{R}^0$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, full-dimensional lattice-polytope convention.
-/
public def IsFullDimensional {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  P.Nonempty ∧ (affineSpan ℝ P).direction = ⊤

/-- **Polynomial counting the lattice points of dilates.** Let $V \subseteq \mathbb{Z}^d$ be a
finite set and let $P \subseteq \mathbb{R}^d$ be the lattice polytope spanned by $V$, its convex
hull. A complex polynomial $E$ counts the lattice points of $P$ when, for every natural number
$k$, $E(k)$ equals the ordinary Ehrhart count $|kP \cap \mathbb{Z}^d|$, the number of points of
$\mathbb{Z}^d$ of the form $kx$ with $x$ a rational point of $P$.

By Ehrhart's theorem such a polynomial exists, and it is unique.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of the Ehrhart polynomial.
-/
public def EhrhartCounts {d : ℕ} (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ) : Prop :=
  ∀ k : ℕ, E.eval (k : ℂ) =
    (ordinaryEhrhartCount d
      {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ latticePolytope vertices} k : ℂ)

end

end MetaMathlibExt
