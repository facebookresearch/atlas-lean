/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Arbitrarily high-dimensional geodesic triangles in ultrametric tree space -/

@[expose] public section

namespace WantedExt.Biology.GeodesicTriangleDimensionWanted

/-- Nonnegative coordinates supported on a clique of `R`. The cliques are the faces of
its flag complex, and their coordinate orthants are glued along common faces. -/
def OrthantPoint (ι : Type*) [Fintype ι] (R : ι → ι → Prop) : Type _ :=
  {x : EuclideanSpace ℝ ι // (∀ i, 0 ≤ x i) ∧ {i | 0 < x i}.Pairwise R}

/-- The closed coordinate orthant indexed by the face `s`. -/
def coordinateOrthant {ι : Type*} [Fintype ι] (s : Finset ι) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, i ∉ s → x i = 0}

/-- The two points belong to a common orthant. -/
def SameOrthant {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (x y : OrthantPoint ι R) : Prop :=
  {i | 0 < x.val i ∨ 0 < y.val i}.Pairwise R

/-- Intrinsic BHV distance: the infimum of the lengths of finite paths whose segments
lie in common orthants, measured using the right-angled Euclidean coordinate metric. -/
noncomputable def bhvDist {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (x y : OrthantPoint ι R) : ℝ :=
  sInf {L | ∃ (k : ℕ) (p : Fin (k + 1) → OrthantPoint ι R),
    p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ i : Fin k, SameOrthant R (p i.castSucc) (p i.succ)) ∧
        L = ∑ i : Fin k, dist (p i.castSucc).val (p i.succ).val}

/-- Closure under metric intervals. In a CAT(0) orthant space, the equality in this
predicate says exactly that `z` lies on the unique geodesic from `x` to `y`. -/
def GeodesicallyConvex {X : Type*} (ρ : X → X → ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, ρ x z + ρ z y = ρ x y → z ∈ S

/-- The smallest geodesically convex set containing the given set. -/
def geodesicConvexHull {X : Type*} (ρ : X → X → ℝ) (S : Set X) : Set X :=
  ⋂₀ {C | S ⊆ C ∧ GeodesicallyConvex ρ C}

/-- The geodesic triangle, including the iterated geodesics between its points. -/
noncomputable def geodesicTriangle {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (a b c : OrthantPoint ι R) : Set (OrthantPoint ι R) :=
  geodesicConvexHull (bhvDist R) {a, b, c}

/-- An orthant space has dimension `k` exactly when its largest faces have `k` rays. -/
def OrthantDimension {ι : Type*} [Fintype ι] (R : ι → ι → Prop) (k : ℕ) : Prop :=
  (∀ s : Finset ι, (s : Set ι).Pairwise R → s.card ≤ k) ∧
    ∃ s : Finset ι, (s : Set ι).Pairwise R ∧ s.card = k

/-- A genuine `d`-simplex in one coordinate orthant, wholly contained in `S`. -/
def ContainsSimplex {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (S : Set (OrthantPoint ι R)) (d : ℕ) : Prop :=
  ∃ (s : Finset ι) (v : Fin (d + 1) → EuclideanSpace ℝ ι),
    (s : Set ι).Pairwise R ∧ AffineIndependent ℝ v ∧
      convexHull ℝ (Set.range v) ⊆ coordinateOrthant s ∧
        convexHull ℝ (Set.range v) ⊆ Subtype.val '' S

/-- Dimension at least `d`, measured by the affine dimension of an intersection with
an orthant. For a geodesically convex set these intersections are Euclidean convex. -/
noncomputable def DimensionAtLeast {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (S : Set (OrthantPoint ι R)) (d : ℕ) : Prop :=
  ∃ s : Finset ι, (s : Set ι).Pairwise R ∧
    d ≤ Module.finrank ℝ
      (affineSpan ℝ ((Subtype.val '' S) ∩ coordinateOrthant s)).direction

/-- Proper clades on exactly `m` labelled leaves, excluding singleton clades. -/
abbrev Clade (m : ℕ) : Type :=
  {C : Finset (Fin m) // 2 ≤ C.card ∧ C ≠ Finset.univ}

/-- Two clades can occur in one rooted tree when nested or disjoint. -/
def NestedOrDisjoint {m : ℕ} (C D : Clade m) : Prop :=
  C.val ⊆ D.val ∨ D.val ⊆ C.val ∨ Disjoint C.val D.val

/-- Ultrametric trees modulo the all-ones direction, in clade-ray coordinates.
Nonnegative lengths on a hierarchy of proper clades parametrize the ultrametric fan;
the common additive offset of pairwise distances is absent from these coordinates. -/
abbrev UltrametricTree (m : ℕ) : Type :=
  OrthantPoint (Clade m) NestedOrDisjoint

/-- For every positive integer `d`, a `2d`-dimensional flag-complex orthant space has
three points whose BHV geodesic triangle contains a nondegenerate `d`-simplex.
Moreover, three ultrametric trees on `2d + 2` leaves have a BHV geodesic triangle of
dimension at least `d`. Thus geodesic triangles have no uniform dimension bound.

Ultrametric trees are represented modulo common additive distances by their clade
lengths. Each orthant carries the right-angled Euclidean metric in these lengths;
`bhvDist` is its intrinsic path metric. Dimension of a geodesically convex set is
measured within orthants, using the affine spans of its Euclidean convex intersections.

Source: B. Lin, B. Sturmfels, X. Tang and R. Yoshida, "Convexity in Tree Spaces",
Theorem 3.4 and Corollary 3.5, arXiv:1510.08797 (2015),
https://doi.org/10.48550/arXiv.1510.08797; SIAM Journal on Discrete Mathematics 31
(2017), 2015–2038, https://doi.org/10.1137/16M1079841. -/
public theorem_wanted exists_high_dimensional_geodesic_triangles (d : ℕ) (hd : 0 < d) :
    (∃ (n : ℕ) (R : Fin n → Fin n → Prop), Std.Symm R ∧
      OrthantDimension R (2 * d) ∧
        ∃ a b c : OrthantPoint (Fin n) R,
          ContainsSimplex R (geodesicTriangle R a b c) d) ∧
    (∃ a b c : UltrametricTree (2 * d + 2),
      DimensionAtLeast NestedOrDisjoint (geodesicTriangle NestedOrDisjoint a b c) d)

end WantedExt.Biology.GeodesicTriangleDimensionWanted
