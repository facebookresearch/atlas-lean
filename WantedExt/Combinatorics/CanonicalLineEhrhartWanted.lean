/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
public import MathlibExt.Combinatorics.CanonicalLineRealInterlacing
public import MathlibExt.Combinatorics.LeibnizInterlacing
public import MathlibExt.Combinatorics.Enumerative.OrdinaryEhrhartCount
public import WantedExt.Combinatorics.WeightedProjectiveSimplexIDPWanted
import Mathlib
public import MathlibExt.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
public import MathlibExt.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero

namespace MetaMathlibExt

open scoped BigOperators
open Filter Polynomial Set

@[expose] public noncomputable section

/-! # Ehrhart polynomials with roots on the canonical line -/

/-- **The basis polynomial $p^1_0$.** The symmetric basis polynomial $p^1_0$ equals the complex
polynomial $2X + 1$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, characteristic case of the `pᵈⱼ` definition.
-/
public theorem pBasis_one_zero : pBasis 1 0 = 2 * X + 1 := by
  simp [pBasis, bBasis]
  ring

/-- **The basis polynomial $p^2_0$.** The symmetric basis polynomial $p^2_0$ equals the complex
polynomial $2(X^2 + X + 1)$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, characteristic case of the `pᵈⱼ` definition.
-/
public theorem pBasis_two_zero : pBasis 2 0 = 2 * (X ^ 2 + X + 1) := by
  have h02 : ¬ (0 : ℕ) = 2 := by decide
  simp only [pBasis, mul_zero, h02, ↓reduceIte, bBasis, Nat.cast_ofNat,
    CharP.cast_eq_zero, sub_zero, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, map_sub,
    map_natCast, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton, Nat.cast_one,
    tsub_zero, sub_self, zero_sub, Int.cast_neg, map_neg, neg_zero, add_zero]
  have hC2 : (C (2 : ℂ) : Polynomial ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by ring, map_add, C_1]
    ring
  rw [hC2]
  ring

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

/-- **Property (♢).** For a complex polynomial $f$ of degree $d$ and a natural number $i$, let
$h^*_i(f)$ be the coefficient of $t^i$ in $(1 - t)^{d+1} \sum_{k \ge 0} f(k)\, t^k$. Then $f$ has
property (♢) when $f \ne 0$ and its $h^*$-coefficients $h^*_0(f), \dots, h^*_d(f)$ are real,
nonnegative and palindromic, that is, $h^*_i(f) = h^*_{d-i}(f)$ for $0 \le i \le d$.

For CL-polynomials the paper notes that palindromicity is automatic; it is kept here as part of
the property.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `(♢)`.
-/
public def HasDiamond (f : Polynomial ℂ) : Prop :=
  f ≠ 0 ∧
    (∀ i ≤ f.natDegree, hStarCoeff f i = hStarCoeff f (f.natDegree - i)) ∧
    ∀ i ≤ f.natDegree, 0 ≤ (hStarCoeff f i).re ∧ (hStarCoeff f i).im = 0

/-- **The set $\Omega_d$ of attainable canonical-line roots.** For a natural number $d$,
$\Omega_d$ is the set of complex numbers $z$ on the canonical line such that $z$ is a root of
some CL-polynomial of degree $d$ satisfying $(\diamondsuit)$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of `Ω_d`.
-/
public def canonicalLineRootSet (d : ℕ) : Set ℂ :=
  {z | z ∈ canonicalLine ∧
    ∃ f : Polynomial ℂ, f.natDegree = d ∧ IsCL f ∧ HasDiamond f ∧ f.IsRoot z}

/-- **Classical bounds on Ehrhart roots.** Let $P \subseteq \mathbb{R}^d$ be a full-dimensional
lattice polytope, the convex hull of a finite set of points of $\mathbb{Z}^d$, and let $E$ be a
complex polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$. Then every
complex root $\alpha$ of $E$ satisfies $|\alpha| \le 1 + (d+1)!$, and every real root $\alpha$
of $E$ satisfies $-d \le \alpha < \lfloor d/2 \rfloor$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 1 (quoting Beck, De Loera, Develin, Pfeifle,
and Stanley, Theorem 1.2).
-/
public theorem_wanted ehrhart_root_classical_bounds {d : ℕ}
    (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ)
    (hfull : IsFullDimensional (latticePolytope vertices))
    (hcount : EhrhartCounts vertices E) :
    (∀ α : ℂ, E.IsRoot α → ‖α‖ ≤ 1 + (d + 1).factorial) ∧
      ∀ α : ℂ, E.IsRoot α → α.im = 0 →
        -(d : ℝ) ≤ α.re ∧ α.re < (d / 2 : ℕ)

/-- **Braun's disc for Ehrhart roots.** Let $P \subseteq \mathbb{R}^d$ be a full-dimensional
lattice polytope, the convex hull of a finite set of points of $\mathbb{Z}^d$, and let $E$ be a
complex polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$. Then every
root $\alpha$ of $E$ lies in the closed disc centered at $-1/2$ with radius $d(d - 1/2)$, that
is, $|\alpha + 1/2| \le d(d - 1/2)$.

By Ehrhart's theorem, $E$ has degree $d$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 2 (quoting Braun, Theorem 1).
-/
public theorem_wanted ehrhart_roots_in_braun_disc {d : ℕ}
    (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ)
    (hfull : IsFullDimensional (latticePolytope vertices))
    (hcount : EhrhartCounts vertices E)
    (α : ℂ) (hroot : E.IsRoot α) :
    ‖α + (1 / 2 : ℝ)‖ ≤ (d : ℝ) * ((d : ℝ) - 1 / 2)

/-- **Hibi's lower bound.** Let $P \subseteq \mathbb{R}^d$ be the lattice polytope spanned by a
finite set of points of $\mathbb{Z}^d$, and suppose that $P$ is full-dimensional. Let $E$ be a
complex polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$, and write
$h^*_i$ for the $h^*$-coefficients of $E$. If $h^*_d \ne 0$, then
$\operatorname{Re} h^*_1 \le \operatorname{Re} h^*_k$ for every $k$ with $1 \le k < d$.

The $h^*$-coefficients are defined as complex numbers, so the inequality compares real parts.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 5 (quoting Hibi's lower bound theorem).
-/
public theorem_wanted hibi_lower_bound {d : ℕ}
    (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ)
    (hfull : IsFullDimensional (latticePolytope vertices))
    (hcount : EhrhartCounts vertices E)
    (htop : hStarCoeff E d ≠ 0) :
    ∀ k, 1 ≤ k → k < d → (hStarCoeff E 1).re ≤ (hStarCoeff E k).re

/-- **The set of attainable canonical-line roots is connected.** For every positive integer $d$,
the set $\Omega_d$ of canonical-line roots of degree-$d$ CL-polynomials satisfying
$(\diamondsuit)$ is a nonempty connected subset of $\mathbb{C}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 6.
-/
public theorem_wanted canonicalLineRootSet_isConnected (d : ℕ) (hd : 0 < d) :
    IsConnected (canonicalLineRootSet d)

/-- The zero polynomial has empty CL-span (its root multiset is empty).
Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2 (definition of `clspan`).
-/
public theorem clspan_zero : clspan 0 = ∅ := by
  simp [clspan]

/-- **Vertices of the standard reflexive simplex.** For a natural number $d$, this is the finite
set of integer points $\{e_1, \dots, e_d, (-1, \dots, -1)\} \subseteq \mathbb{Z}^d$, where
$e_1, \dots, e_d$ are the standard basis vectors of $\mathbb{Z}^d$, so that
$(-1, \dots, -1) = -(e_1 + \dots + e_d)$. These points are the vertices of the standard
reflexive simplex $\Delta^d_{\mathrm{sr}}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2.2 (definition of `Δᵈ_sr`).
-/
public def standardReflexiveSimplexVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  insert (fun _ => -1) (Finset.univ.image fun i : Fin d => Pi.single i 1)

/-- **The all-minus-one vector is a vertex of the standard reflexive simplex.** For every natural
number $d$, let $e_1, \dots, e_d$ be the standard basis vectors of $\mathbb{Z}^d$. Then the
point $-(e_1 + \dots + e_d) = (-1, \dots, -1)$ belongs to the vertex set
$\{e_1, \dots, e_d, -(e_1 + \dots + e_d)\}$ of the standard reflexive simplex $\Delta^d_{sr}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2.2 (definition of `Δᵈ_sr`).
-/
public theorem neg_one_mem_standardReflexiveSimplexVertices (d : ℕ) :
    (fun _ => -1) ∈ standardReflexiveSimplexVertices d := by
  simp [standardReflexiveSimplexVertices]

/-- **Ehrhart CL-spans of reflexive polytopes in dimension at most 9.** Let $d \le 9$, let
$P \subseteq \mathbb{R}^d$ be the convex hull of a finite set of integer points, and suppose
that $P$ is reflexive. Let $\Delta^d_{sr}$ be the standard reflexive simplex, with vertices
$e_1, \dots, e_d$ and $-(e_1 + \cdots + e_d)$. Let $E$ and $E'$ be complex polynomials such
that, for every natural number $k$, $E(k)$ is the number of integer points of $kP$ and $E'(k)$
is the number of integer points of $k\Delta^d_{sr}$. Then
$\operatorname{clspan} E \subseteq \operatorname{clspan} E'$.

Reflexivity is Hibi's interior-point characterization, up to a lattice translation, which does
not change the Ehrhart polynomial.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 4.
-/
public theorem_wanted clspan_ehrhart_subset_standardReflexiveSimplex {d : ℕ} (hd : d ≤ 9)
    (vertices : Finset (Fin d → ℤ)) (hP : IsReflexive (latticePolytope vertices))
    (E E' : Polynomial ℂ)
    (hE : EhrhartCounts vertices E) (hE' : EhrhartCounts (standardReflexiveSimplexVertices d) E') :
    clspan E ⊆ clspan E'

end

end MetaMathlibExt
