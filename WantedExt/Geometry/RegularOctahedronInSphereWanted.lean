/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Geometry.RegularOctahedronInSphereWanted

open scoped Topology

/-- **Ambient Euclidean space.** For a natural number `n`, the real Euclidean space `ℝ^n`:
`n`-tuples of reals with the standard inner product and norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Convex polytope.** A convex polytope in `ℝ^n` is given by its vertex set: a finite
nonempty set `V ⊆ ℝ^n` that equals the set of extreme points of its convex hull `conv V`.
The polytope itself is the convex set `conv V`. -/
structure ConvexPolytope (n : ℕ) where
  vertices : Finset (E n)
  vertices_nonempty : vertices.Nonempty
  vertices_eq_extremePoints :
    (vertices : Set (E n)) =
      Set.extremePoints ℝ (convexHull ℝ ((vertices : Set (E n))))

namespace ConvexPolytope

/-- **Underlying set of a convex polytope.** The underlying set of a convex polytope `P` in
`ℝ^n` is the convex hull of its vertex set. -/
def toSet {n : ℕ} (P : ConvexPolytope n) : Set (E n) :=
  convexHull ℝ ((P.vertices : Set (E n)))

/-- **Dimension of a convex polytope.** The dimension of a convex polytope `P ⊆ ℝ^n` is its
affine dimension: the dimension of the real vector space spanned by the differences `x - y`
of points `x, y ∈ P`. -/
noncomputable def dim {n : ℕ} (P : ConvexPolytope n) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P.toSet)

/-- **Full-dimensional convex polytope.** A convex polytope `P ⊆ ℝ^n` is full-dimensional if
its dimension equals `n`. -/
def IsFullDim {n : ℕ} (P : ConvexPolytope n) : Prop := P.dim = n

/-- **Face of a convex polytope.** A face of a convex polytope `P ⊆ ℝ^n` is a nonempty set
of the form `{x ∈ P : ℓ y ≤ ℓ x for all y ∈ P}` for some linear functional `ℓ` on `ℝ^n`,
that is, the set of points where `ℓ` attains its maximum over `P`. Taking `ℓ = 0` shows
that `P` itself is a face. -/
def IsFace {n : ℕ} (P : ConvexPolytope n) (F : Set (E n)) : Prop :=
  IsExposed ℝ P.toSet F ∧ F.Nonempty

/-- **Affine dimension of a set.** For `F ⊆ ℝ^n`, its affine dimension is the dimension of
the real vector space spanned by the differences `x - y` with `x, y ∈ F`. The empty set and
every single point get dimension `0`, since `vectorSpan` spans differences (`vectorSpan_singleton`
gives `⊥` for any point). -/
noncomputable def faceDim {n : ℕ} (F : Set (E n)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

/-- **Flag of a convex polytope.** A flag of `P ⊆ ℝ^n` is a sequence `F₀, …, Fₙ₋₁` of faces
of `P` with `faceDim (F k) = k` and `F i ⊂ F j` for `i < j`. Dimensions are affine, so
singletons have dimension `0` (see `faceDim`). -/
structure Flag {n : ℕ} (P : ConvexPolytope n) where
  face : Fin n → Set (E n)
  isFace : ∀ k, P.IsFace (face k)
  dim_eq : ∀ k : Fin n, faceDim (face k) = k.val
  strict_mono : ∀ i j : Fin n, i < j → face i ⊂ face j

/-- **Rigid motions.** The rigid motions of `ℝ^n` are the affine isometric bijections
`ℝ^n → ℝ^n`. -/
abbrev Isom (n : ℕ) := E n ≃ᵃⁱ[ℝ] E n

/-- **Symmetry of a convex polytope.** An affine isometry `φ` of `ℝ^n` is a symmetry of a
convex polytope `P ⊆ ℝ^n` if `φ P = P`. -/
def isSymmetry {n : ℕ} (P : ConvexPolytope n) (φ : Isom n) : Prop :=
  ((φ : E n → E n)) '' P.toSet = P.toSet

/-- **Regular convex polytope.** A convex polytope `P ⊆ ℝ^n` is regular (Platonic) if it is
full-dimensional and for any two flags there is an affine isometry `φ` of `ℝ^n` with
`φ P = P` and `φ (F k) = G k` for every `k < n`. -/
def IsRegular {n : ℕ} (P : ConvexPolytope n) : Prop :=
  P.IsFullDim ∧
    ∀ F G : P.Flag, ∃ φ : Isom n,
      P.isSymmetry φ ∧
        ∀ k : Fin n, ((φ : E n → E n)) '' F.face k = G.face k

end ConvexPolytope

/-- **Edges of an octahedron.** Two points `x` and `y` of `E 3` form an edge of a convex
polytope `P` when both are vertices of `P`, they are distinct, the segment between them
(the convex hull of `{x, y}`) is an exposed face of `P`, and that segment is one-dimensional.

The dimension is counted affinely: `vectorSpan` spans differences, so by
`affineSpan_convexHull` and `vectorSpan_pair` the span is `ℝ ∙ (x -ᵥ y)`, of rank one for
`x ≠ y`. -/
def IsEdge (P : ConvexPolytope 3) (x y : E 3) : Prop :=
  x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
    P.IsFace (convexHull ℝ ({x, y} : Set (E 3))) ∧
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({x, y} : Set (E 3)))) = 1

/--
**Inscribing a regular octahedron in a sphere.** In Euclidean three-space, let `S` be the sphere
of diameter `D > 0` with centre `c`. One can construct a regular octahedron whose six vertices are
the endpoints of three mutually perpendicular diameters of `S`: for some orthonormal triple `u`,
the vertices are `c ± (D / 2) • u i`. Its edge length `a` satisfies `D ^ 2 = 2 * a ^ 2`.

Regularity is flag-transitive `ConvexPolytope.IsRegular`; affine dimensions are
`Module.finrank ℝ (vectorSpan ℝ ·)`, zero on singletons since `vectorSpan` spans differences
(cf. `vectorSpan_singleton`).

Source: Euclid, _Elements_, Book XIII, Proposition 14
(https://mathcs.clarku.edu/~djoyce/elements/bookXIII/propXIII14.html), construction and D. E.
Joyce's guide to the three diameters.
-/
public theorem_wanted regular_octahedron_in_sphere (c : E 3) (D : ℝ) (hD : 0 < D) :
    ∃ (P : ConvexPolytope 3) (a : ℝ), 0 < a ∧ P.IsRegular ∧
      P.vertices.card = 6 ∧
      (∃ u : Fin 3 → E 3, Orthonormal ℝ u ∧
        (P.vertices : Set (E 3)) =
          {x | ∃ i : Fin 3, x = c + (D / 2) • u i ∨ x = c - (D / 2) • u i}) ∧
      (P.vertices : Set (E 3)) ⊆ Metric.sphere c (D / 2) ∧
      (∀ x y : E 3, IsEdge P x y → dist x y = a) ∧
      D ^ 2 = 2 * a ^ 2

end MathlibExt.Geometry.RegularOctahedronInSphereWanted
