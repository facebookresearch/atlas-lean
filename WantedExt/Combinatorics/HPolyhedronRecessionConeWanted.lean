/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Polyhedral cones, H-polyhedra, and recession cones

An H-polyhedron in `ℝⁿ` is the intersection of finitely many closed affine
halfspaces; a polyhedral cone is the homogeneous case; the recession cone of a
nonempty H-polyhedron `P(A, b)` is the polyhedral cone of directions `d` with
`A d ≤ 0`, and its lineality space is `ker A`.

Sources:
A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986
(paperback 1998), Ch. 7-8 (§7.1-7.2, §8.2).
G. M. Ziegler, _Lectures on Polytopes_, Graduate Texts in Mathematics 152,
Springer, 1995, Lecture 1, pp. 27-31.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone

@[expose] public section

namespace MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted

open Matrix
open scoped BigOperators Pointwise

/-!
# Polyhedral cones, H-polyhedra, and recession cones

An **H-polyhedron** `P(A, b)` (`hPolyhedron`, defined in
`MathlibExt.Combinatorics.HPolyhedronRecessionCone`) is rational
(`IsRationalPolyhedron`) for rational data and a polytope (`IsPolytope`) when
bounded. The **polyhedral cone** (`polyhedralCone`) is defined in
`MathlibExt.Combinatorics.HPolyhedronRecessionCone`. The **finitely generated
cone** (`fgCone`) spanned by a finite set `R` is the set of nonnegative linear
combinations of members of `R`. The **recession cone** (`recessionCone`) and the
**lineality space** (`linealitySpace`) are defined in
`MathlibExt.Combinatorics.HPolyhedronRecessionCone`; a polyhedron is **pointed**
(`IsPointed`) when the lineality space is `{0}`.
-/

/-- **Rational polyhedron.** The pair `(A, b)` defining the H-polyhedron `P(A, b)` is
rational when the constraint matrix `A` and the right-hand side `b` have rational entries;
this is a property of the pair, not of the set `P(A, b)`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsRationalPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Prop :=
  ∃ (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ),
    A = Aq.map Rat.cast ∧ b = fun i => (bq i : ℝ)

/-- **Polytope.** An H-polyhedron is a polytope when it is bounded.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsPolytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Prop :=
  Bornology.IsBounded (hPolyhedron A b)

/-- **Finitely generated cone.** The cone spanned by a finite set `R ⊆ ℝⁿ` is
the set of sums `∑ r ∈ R, λ_r r` with coefficients `λ_r ≥ 0` (the weights are
functions on all of `ℝⁿ`, supported on `R`). The empty set spans `{0}`
(`fgCone_empty`).

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def fgCone {n : ℕ} (R : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∃ w : (Fin n → ℝ) → ℝ, (∀ r ∈ R, 0 ≤ w r) ∧ (∀ r ∉ R, w r = 0) ∧
    ∑ r ∈ R, w r • r = y}

/-- **Cone spanned by the empty set.** With no generators the only nonnegative
combination is the empty sum `0`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.2. -/
theorem fgCone_empty {n : ℕ} : fgCone (∅ : Finset (Fin n → ℝ)) = {0} := by
  ext y
  simp only [fgCone, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, _, _, hsum⟩
    rw [Finset.sum_empty] at hsum
    exact hsum.symm
  · intro hy
    refine ⟨0, fun r _ => le_rfl, fun r _ => rfl, ?_⟩
    rw [Finset.sum_empty]
    exact hy.symm

/-- **Pointed polyhedron.** A set `P ⊆ ℝⁿ`, such as a polyhedron, is pointed when
its lineality space is `{0}`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§8.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsPointed {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  linealitySpace P = {0}

end MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted
