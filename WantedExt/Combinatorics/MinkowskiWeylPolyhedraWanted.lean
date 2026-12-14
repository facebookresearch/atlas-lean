/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone
public import WantedExt.Combinatorics.HPolyhedronRecessionConeWanted

/-!
# Minkowski–Weyl decomposition theorem for polyhedra

A nonempty set `P ⊆ ℝⁿ` is an H-polyhedron `{x | A x ≤ b}` if and only if it is the Minkowski
sum `conv V + cone R` of the convex hull of a nonempty finite set `V` and the cone spanned by a
finite set `R`. The statement also gives the recession cone of `P`, the bounded case and the
rational case, and extends the equivalence to the empty set.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.MinkowskiWeylPolyhedraWanted

open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted
open scoped Pointwise

/-- **Minkowski–Weyl decomposition theorem for polyhedra.** Let `n ≥ 0` and `P ⊆ ℝⁿ`, where
`ℝⁿ` is `Fin n → ℝ`. For a real `m × n` matrix `A` and `b ∈ ℝᵐ`, write
`P(A, b) = {x ∈ ℝⁿ | A x ≤ b}` (componentwise) for the H-polyhedron `hPolyhedron A b`. Write
`conv V` for the convex hull of `V`; `cone R = {∑ r ∈ R, λ_r r | λ_r ≥ 0}` for the cone
`fgCone R` spanned by a finite set `R`, so that `cone ∅ = {0}`; `X + Y = {x + y | x ∈ X, y ∈ Y}`
for the Minkowski sum; `rec P = {d | x + t d ∈ P for all x ∈ P and all t ≥ 0}` for the
recession cone `recessionCone P`; and `ℚⁿ ⊆ ℝⁿ` for the points with rational coordinates.

If `P` is nonempty, then:

* `P = P(A, b)` for some `m ≥ 0`, `A` and `b` if and only if `P = conv V + cone R` for some
  finite sets `V, R ⊆ ℝⁿ` with `V ≠ ∅`;
* in any such decomposition, that is, for all finite sets `V, R ⊆ ℝⁿ` with `V ≠ ∅` and
  `P = conv V + cone R`, `rec P = cone R`;
* for all `m`, `A` and `b` with `P = P(A, b)`, `P(A, b)` is a polytope (`IsPolytope A b`, that
  is, it is bounded) if and only if `P = conv V + cone ∅` for some finite set `V ⊆ ℝⁿ` with
  `V ≠ ∅`, that is, if and only if `R` may be taken empty;
* `P = P(A, b)` for some `m` and some `A` and `b` with rational entries
  (`IsRationalPolyhedron A b`) if and only if `P = conv V + cone R` for some finite sets
  `V, R ⊆ ℚⁿ` with `V ≠ ∅`.

For every `P ⊆ ℝⁿ`, empty or not, `P = P(A, b)` for some `m`, `A` and `b` if and only if
`P = conv V + cone R` for some finite sets `V, R ⊆ ℝⁿ`, where now `V = ∅` is allowed. Since
`conv ∅ = ∅`, the convention `conv ∅ + cone R = ∅` holds for every `R`; it extends the
equivalence to all polyhedra.

Sources:
- [A. Schrijver, *Theory of Linear and Integer Programming* (Ch. 7, §7.2)][schrijver1986tlip]
- [G. M. Ziegler, *Lectures on Polytopes* (Lecture 1, §1.1–1.2)][ziegler1995polytopes]
- [M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming* (Ch. 3)][conforti2014integer]
- [A. Paffenholz, *Polyhedral Geometry and Linear Optimization* (Def. 2.1, p. 2–1;
  Thm. 2.8 and Cor. 2.9, p. 2–3; Prop. 2.15, p. 2–6; introduction of Ch. 5,
  p. 5–1)][paffenholz2013polyhedral], which restates every clause. Cor. 2.9 states the bounded
  clause as: a polyhedron is the convex hull of finitely many points if and only if it is
  bounded. Prop. 2.15 (1), `rec P = cone R`, leaves out the hypothesis `P ≠ ∅` that its proof
  uses. Ch. 5 states the rational clause for `P = conv X + cone Y + lin Z`; here
  `lin Z = cone (Z ∪ (-Z))` is part of `cone R`.
- [K. Fukuda, *Lecture: Polyhedral Computation, Spring 2016* (Thm. 3.9, p. 19, and the remark
  after it, p. 20; Thm. 3.12 (a) and (d), p. 22; Thm. 3.17, p. 23)][fukuda2016polyhedral], for
  the equivalence, `rec P = cone R`, the bounded clause and the rational clause from rational
  `A, b` to rational `V, R`. Thm. 3.12 (a) is stated for `P = Q + C` with a polytope `Q` (a
  bounded polyhedron) and a polyhedral cone `C`, as `conv V` and `cone R` are by Thms. 3.9
  and 3.10, and Thm. 3.17 also bounds the sizes of the rational generators.
-/
public theorem_wanted minkowski_weyl {n : ℕ} (P : Set (Fin n → ℝ)) :
    (P.Nonempty →
      ((∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), P = hPolyhedron A b) ↔
        ∃ V R : Finset (Fin n → ℝ), V.Nonempty ∧
          P = convexHull ℝ (V : Set (Fin n → ℝ)) + fgCone R) ∧
      (∀ V R : Finset (Fin n → ℝ), V.Nonempty →
        P = convexHull ℝ (V : Set (Fin n → ℝ)) + fgCone R → recessionCone P = fgCone R) ∧
      (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), P = hPolyhedron A b →
        (IsPolytope A b ↔ ∃ V : Finset (Fin n → ℝ), V.Nonempty ∧
          P = convexHull ℝ (V : Set (Fin n → ℝ)) + fgCone ∅)) ∧
      ((∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
          IsRationalPolyhedron A b ∧ P = hPolyhedron A b) ↔
        ∃ V R : Finset (Fin n → ℝ), V.Nonempty ∧
          (∀ v ∈ V, ∃ q : Fin n → ℚ, v = fun i => (q i : ℝ)) ∧
          (∀ r ∈ R, ∃ q : Fin n → ℚ, r = fun i => (q i : ℝ)) ∧
          P = convexHull ℝ (V : Set (Fin n → ℝ)) + fgCone R)) ∧
    ((∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), P = hPolyhedron A b) ↔
      ∃ V R : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ)) + fgCone R)

end MathlibExt.Combinatorics.MinkowskiWeylPolyhedraWanted
