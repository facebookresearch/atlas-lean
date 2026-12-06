/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.RNABranchingPolytope
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Basic

/-! # The RNA branching polytope and its normal fan

The model (plane trees, edge counts, the loop counts `nonRootCount`, the count vector, the
polytope `rnaPolytope` and the trees `starTree`, `pathTree`, `broomTree`) is the proved model
`Domains.Biology.ComputationalBiology.RNABranchingPolytope`; this module adds only the face,
normal-fan and branching-type notions that the full description needs. -/

@[expose] public section

namespace WantedExt.Biology.RNABranchingPolytopeWanted

open scoped BigOperators
open Domains.Biology.ComputationalBiology.RNABranchingPolytope

noncomputable section

/-- **Plane trees with `n` edges.** For `n : ℕ`, the set of plane trees `t` with
`numEdges t = n`. -/
def trees (n : ℕ) : Set PlaneTree := {t | numEdges t = n}

/-- **Branching contribution.** For `n : ℕ`, `α β : ℝ` and a plane tree `t`, the two
count-dependent sums of the linear multibranch-loop energy:
`α * ∑_{k=2}^{n} d_k(t) + β * ∑_{k=2}^{n} (k - 1) * d_k(t)`, where `d_k(t) = nonRootCount k t`
is the number of non-root vertices of `t` with exactly `k` children. -/
def branchingContribution (n : ℕ) (α β : ℝ) (t : PlaneTree) : ℝ :=
  α * (∑ k ∈ Finset.Icc 2 n, (nonRootCount k t : ℝ)) +
    β * (∑ k ∈ Finset.Icc 2 n, ((k : ℝ) - 1) * nonRootCount k t)

/-- **Odd-case vertices.** For `n : ℕ`, the four points `(1, (n + 1)/2, 0)`,
`(1, n - 1, 0)`, `(1, 1, n - 1)` and `(n, n, 0)` of `ℝ × ℝ × ℝ`, indexed by `Fin 4`. -/
def oddVertices (n : ℕ) : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1, ((n : ℝ) + 1) / 2, 0), (1, (n : ℝ) - 1, 0), (1, 1, (n : ℝ) - 1), ((n : ℝ), (n : ℝ), 0)]

/-- **Even-case vertices.** For `n : ℕ`, the six points `(1, (n + 2)/2, 0)`, `(1, n/2, 1)`,
`(2, (n + 2)/2, 0)`, `(1, n - 1, 0)`, `(1, 1, n - 1)` and `(n, n, 0)` of `ℝ × ℝ × ℝ`, indexed
by `Fin 6`. -/
def evenVertices (n : ℕ) : Fin 6 → ℝ × ℝ × ℝ :=
  ![(1, ((n : ℝ) + 2) / 2, 0), (1, (n : ℝ) / 2, 1), (2, ((n : ℝ) + 2) / 2, 0),
    (1, (n : ℝ) - 1, 0), (1, 1, (n : ℝ) - 1), ((n : ℝ), (n : ℝ), 0)]

/-- **Vertex set.** For `n : ℕ`, the range of `evenVertices n` when `n` is even and of
`oddVertices n` when `n` is odd. -/
def vertices (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  if Even n then Set.range (evenVertices n) else Set.range (oddVertices n)

/-- **Candidate facet normals.** For `n : ℕ`, the five vectors, indexed by `Fin 5`,
`(1, 0, 0)`, `(0, 0, 1)`, `(-1, 2, 1)`, `(1, 1 - n, 2 - n)` and `(0, 1, 1)`. Paired with
`bounds n`, the first four give the facets for every `n` and the fifth gives a facet only
when `n` is even (`facetIndices n`). -/
def normals (n : ℕ) : Fin 5 → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (0, 0, 1), (-1, 2, 1), (1, 1 - (n : ℝ), 2 - (n : ℝ)), (0, 1, 1)]

/-- **Facet bounds.** For `n : ℕ`, the five numbers, indexed by `Fin 5`, `1`, `0`, `n`,
`2n - n^2` and `(n + 2)/2`, the right-hand sides of the inequalities
`dot (normals n i) x ≥ bounds n i`. -/
def bounds (n : ℕ) : Fin 5 → ℝ :=
  ![1, 0, (n : ℝ), 2 * (n : ℝ) - (n : ℝ) ^ 2, ((n : ℝ) + 2) / 2]

/-- **Facet indices.** For `n : ℕ`, all of `Fin 5` when `n` is even and `{0, 1, 2, 3}` when
`n` is odd. -/
def facetIndices (n : ℕ) : Finset (Fin 5) :=
  if Even n then Finset.univ else {0, 1, 2, 3}

/-- **Facet of index `i`.** For `n : ℕ` and `i : Fin 5`, the set of points `x` of
`rnaPolytope n` with `dot (normals n i) x = bounds n i`. -/
def facet (n : ℕ) (i : Fin 5) : Set (ℝ × ℝ × ℝ) :=
  {x ∈ rnaPolytope n | dot (normals n i) x = bounds n i}

/-- **Faces.** For `n : ℕ`, the nonempty exposed faces of `rnaPolytope n` (in the sense of
`IsExposed`), the whole polytope included. -/
def faces (n : ℕ) : Set (Set (ℝ × ℝ × ℝ)) :=
  {F | F.Nonempty ∧ IsExposed ℝ (rnaPolytope n) F}

/-- **Facets.** For `n : ℕ`, the faces of `rnaPolytope n` whose affine span has a direction of
dimension `2`. -/
def facets (n : ℕ) : Set (Set (ℝ × ℝ × ℝ)) :=
  {F ∈ faces n | Module.finrank ℝ (affineSpan ℝ F).direction = 2}

/-- **Normal cone of a face.** For `n : ℕ` and a set `F`, the set of `θ` such that
`dot θ x ≤ dot θ y` for every `x ∈ F` and every `y ∈ rnaPolytope n`, so that `θ` minimizes on
all of `F`. -/
def faceNormalCone (n : ℕ) (F : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {θ | ∀ x ∈ F, ∀ y ∈ rnaPolytope n, dot θ x ≤ dot θ y}

/-- **Normal fan.** For `n : ℕ`, the set of normal cones `faceNormalCone n F` of the faces
`F` of `rnaPolytope n`. -/
def normalFan (n : ℕ) : Set (Set (ℝ × ℝ × ℝ)) := faceNormalCone n '' faces n

/-- **Generated cone.** For a set `S`, the set consisting of `0` and all nonnegative linear
combinations of finitely many elements of `S`, the convex cone generated by `insert 0 S`. -/
def generatedCone (S : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  (ConvexCone.hull ℝ (insert 0 S) : Set (ℝ × ℝ × ℝ))

/-- **Rays of the normal fan.** For `n : ℕ`, the cones of `normalFan n` whose linear span has
dimension `1`. -/
def fanRays (n : ℕ) : Set (Set (ℝ × ℝ × ℝ)) :=
  {C ∈ normalFan n | Module.finrank ℝ (Submodule.span ℝ C) = 1}

/-- **Incident normals.** For `n : ℕ` and a set `F`, the set of vectors `normals n i` with
`i ∈ facetIndices n` and `F ⊆ facet n i`: the normals of exactly the facets containing `F`. -/
def incidentNormals (n : ℕ) (F : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {v | ∃ i ∈ facetIndices n, F ⊆ facet n i ∧ v = normals n i}

/-- **Lattice points.** For a set `S`, the points of `S` all three of whose coordinates are
integers. -/
def latticePoints (S : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {x ∈ S | ∃ z : ℤ × ℤ × ℤ, x = ((z.1 : ℝ), (z.2.1 : ℝ), (z.2.2 : ℝ))}

/-- **Distinguished facet.** For `n : ℕ`, the triangle with vertices `(1, 1, n - 1)`,
`(1, n - 1, 0)` and `(n, n, 0)`, the convex hull of these three points. -/
def distinguishedFacet (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(1, 1, (n : ℝ) - 1), (1, (n : ℝ) - 1, 0), ((n : ℝ), (n : ℝ), 0)}

/-- **Full binary trees as plane trees.** The embedding of `BinaryTree Unit` into plane trees:
the empty binary tree goes to `leaf`, and a binary node with subtrees `l` and `r` goes to the
plane tree whose root has exactly the two children `binaryTree l` and `binaryTree r`, in this
order. -/
def binaryTree : BinaryTree Unit → PlaneTree
  | .nil => leaf
  | .node _ l r => .node () [binaryTree l, binaryTree r]

/-- **Binary tree on a stem.** For `b : BinaryTree Unit`, the plane tree whose root has the
single child `binaryTree b`. -/
def binaryStem (b : BinaryTree Unit) : PlaneTree := .node () [binaryTree b]

/-- **Minimal branching.** A plane tree `t` has minimal branching if its root has exactly one
child (`rootDegree t = 1`), no non-root vertex has exactly one child (`nonRootCount 1 t = 0`),
and no non-root vertex has three or more children: one helix in the exterior loop, no internal
loops or bulges, and only 3-way multiloops. -/
def MinimalBranching (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ nonRootCount 1 t = 0 ∧ ∀ k, 3 ≤ k → nonRootCount k t = 0

/-- **One internal loop.** A plane tree `t` has one internal loop if its root has exactly one
child (`rootDegree t = 1`), exactly one non-root vertex has exactly one child
(`nonRootCount 1 t = 1`), and no non-root vertex has three or more children: one helix in the
exterior loop, one internal loop or bulge, and only 3-way multiloops. -/
def OneInternalLoop (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ nonRootCount 1 t = 1 ∧ ∀ k, 3 ≤ k → nonRootCount k t = 0

/-- **One four-way loop.** A plane tree `t` has one four-way loop if its root has exactly one
child (`rootDegree t = 1`), no non-root vertex has exactly one child (`nonRootCount 1 t = 0`),
exactly one non-root vertex has exactly three children (`nonRootCount 3 t = 1`), and no non-root
vertex has four or more children: one helix in the exterior loop, no internal loops or bulges,
one 4-way multiloop, and all other multiloops 3-way. -/
def OneFourWayLoop (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ nonRootCount 1 t = 0 ∧ nonRootCount 3 t = 1 ∧
    ∀ k, 4 ≤ k → nonRootCount k t = 0

/-- **Two exterior helices.** A plane tree `t` has two exterior helices if its root has exactly
two children (`rootDegree t = 2`), no non-root vertex has exactly one child
(`nonRootCount 1 t = 0`), and no non-root vertex has three or more children: two helices in the
exterior loop, no internal loops or bulges, and only 3-way multiloops. -/
def TwoExteriorHelices (t : PlaneTree) : Prop :=
  rootDegree t = 2 ∧ nonRootCount 1 t = 0 ∧ ∀ k, 3 ≤ k → nonRootCount k t = 0

/-- **Optimal tree.** For `n : ℕ`, `θ` and a plane tree `t`, `t` is optimal if it has `n`
edges and `dot θ (countVector t) ≤ dot θ (countVector u)` for every plane tree `u` with `n`
edges. -/
def Optimal (n : ℕ) (θ : ℝ × ℝ × ℝ) (t : PlaneTree) : Prop :=
  t ∈ trees n ∧ ∀ u ∈ trees n, dot θ (countVector t) ≤ dot θ (countVector u)

/-- **Generic parameters.** For `n : ℕ`, a vector `θ` is generic if `dot θ v ≠ dot θ w` for
any two distinct points `v`, `w` of `vertices n`. -/
def Generic (n : ℕ) (θ : ℝ × ℝ × ℝ) : Prop :=
  ∀ v ∈ vertices n, ∀ w ∈ vertices n, v ≠ w → dot θ v ≠ dot θ w

/-- **Description of the RNA branching polytope and its normal fan.** Let `n ≥ 5`, write
`P = rnaPolytope n` and `x = (r, d₀, d₁)` for the count vector. Then:
the plane trees with `n` edges form a finite set; for each such tree
`∑_{k=2}^{n} d_k = n - d₀ - d₁` and `∑_{k=2}^{n} (k - 1) d_k = d₀ - r`, so that
`branchingContribution n α β t = α n + dot (-β, β - α, -α) (countVector t)`;
for odd `n`, `P` is the convex hull of the four affinely independent points `oddVertices n`,
which are its extreme points; for even `n`, `P` is the convex hull of the six points
`evenVertices n`, which are its extreme points;
`P` is cut out by `-r + 2d₀ + d₁ ≥ n`, `r ≥ 1`, `r + (1 - n)d₀ + (2 - n)d₁ ≥ 2n - n²`,
`d₁ ≥ 0` and, for even `n`, `d₀ + d₁ ≥ (n + 2)/2`;
the facets are exactly the sets `facet n i`, `i ∈ facetIndices n`;
the rays of the normal fan are exactly the cones generated by one `normals n i`,
`i ∈ facetIndices n`, and the normal cone of every face is the cone generated by its incident
normals;
`distinguishedFacet n = facet n 3` and its relative interior has no lattice point;
for odd `n`, the relative interior of every other facet has `(n - 3)²/4` lattice points, the
relative boundary of `P` has `(3n² - 8n + 13)/4` lattice points, and each of them is the count
vector of a tree with `n` edges;
for a tree `t` with `n` edges, `countVector t = (n, n, 0)` iff `t = starTree n`,
`countVector t = (1, 1, n - 1)` iff `t = pathTree n`, and `countVector t = (1, n - 1, 0)` iff
`t = broomTree n`;
for odd `n`, the trees at `oddVertices n 0` are exactly those with minimal branching, they are in
bijection with the binary trees with `(n - 1)/2` nodes through `binaryStem`, and there are
`catalan ((n - 1)/2)` of them;
for even `n`, no tree has minimal branching, and the trees at `evenVertices n 1`, `0` and `2` are
exactly those with one internal loop, one four-way loop and two exterior helices;
for `θ ≠ 0`, no tree whose count vector lies in the interior of `P` is optimal; for every face
`F`, every `θ` in its normal cone and every tree whose count vector lies in the relative interior
of `F` is optimal; every `θ` determines a unique face `F`, the set of minimizers of `dot θ` on
`P`, with `θ` in the relative interior of its normal cone, and the optimal trees are exactly
those with count vector in `F`; and for generic `θ` there is a vertex `v`, realized by a tree,
such that the optimal trees are exactly those with count vector `v`.

Source: V. Hower and C. E. Heitsch, "Parametric Analysis of RNA Branching Configurations",
Bulletin of Mathematical Biology 73 (2011), 754–776,
https://doi.org/10.1007/s11538-010-9607-3. Numbering follows "Parametric analysis of RNA
folding", arXiv:0904.3700 v1 (2009), Section 2.1, Equation (3); Section 3.1,
Proposition 3.1.1; Section 3.2, opening paragraph and Proposition 3.2.1; Section 3.3.1,
Proposition 3.3.1 and its following Remark; Sections 3.3.2 and 4,
https://doi.org/10.48550/arXiv.0904.3700. -/
public theorem_wanted branchingPolytope_description (n : ℕ) (hn : 5 ≤ n) :
    (trees n).Finite ∧
    (∀ t ∈ trees n,
      (∑ k ∈ Finset.Icc 2 n, (nonRootCount k t : ℤ)) =
        (n : ℤ) - nonRootCount 0 t - nonRootCount 1 t ∧
      (∑ k ∈ Finset.Icc 2 n, ((k : ℤ) - 1) * nonRootCount k t) =
        (nonRootCount 0 t : ℤ) - rootDegree t) ∧
    (∀ α β : ℝ, ∀ t ∈ trees n,
      branchingContribution n α β t = α * (n : ℝ) + dot (-β, β - α, -α) (countVector t)) ∧
    (Odd n → rnaPolytope n = convexHull ℝ (Set.range (oddVertices n)) ∧
      (rnaPolytope n).extremePoints ℝ = Set.range (oddVertices n) ∧
      AffineIndependent ℝ (oddVertices n)) ∧
    (Even n → rnaPolytope n = convexHull ℝ (Set.range (evenVertices n)) ∧
      (rnaPolytope n).extremePoints ℝ = Set.range (evenVertices n)) ∧
    (rnaPolytope n = {x | -x.1 + 2 * x.2.1 + x.2.2 ≥ (n : ℝ) ∧ x.1 ≥ 1 ∧
      x.1 + (1 - (n : ℝ)) * x.2.1 + (2 - (n : ℝ)) * x.2.2 ≥ 2 * (n : ℝ) - (n : ℝ) ^ 2 ∧
      x.2.2 ≥ 0 ∧ (Even n → x.2.1 + x.2.2 ≥ ((n : ℝ) + 2) / 2)}) ∧
    (facets n = facet n '' (facetIndices n : Set (Fin 5))) ∧
    (fanRays n = {C | ∃ i ∈ facetIndices n, C = generatedCone {normals n i}}) ∧
    (∀ F ∈ faces n, faceNormalCone n F = generatedCone (incidentNormals n F)) ∧
    (distinguishedFacet n = facet n 3 ∧
      latticePoints (intrinsicInterior ℝ (distinguishedFacet n)) = ∅) ∧
    (Odd n →
      (∀ F ∈ facets n, F ≠ distinguishedFacet n →
        (latticePoints (intrinsicInterior ℝ F)).Finite ∧
        ((latticePoints (intrinsicInterior ℝ F)).ncard : ℚ) = ((n : ℚ) - 3) ^ 2 / 4) ∧
      (latticePoints (intrinsicFrontier ℝ (rnaPolytope n))).Finite ∧
      ((latticePoints (intrinsicFrontier ℝ (rnaPolytope n))).ncard : ℚ) =
        (3 * (n : ℚ) ^ 2 - 8 * (n : ℚ) + 13) / 4 ∧
      latticePoints (intrinsicFrontier ℝ (rnaPolytope n)) ⊆ countVector '' trees n) ∧
    (∀ t ∈ trees n,
      (countVector t = ((n : ℝ), (n : ℝ), 0) ↔ t = starTree n) ∧
      (countVector t = (1, 1, (n : ℝ) - 1) ↔ t = pathTree n) ∧
      (countVector t = (1, (n : ℝ) - 1, 0) ↔ t = broomTree n)) ∧
    (Odd n →
      (∀ t ∈ trees n, countVector t = oddVertices n 0 ↔ MinimalBranching t) ∧
      (∃ e : {t : PlaneTree // t ∈ trees n ∧ countVector t = oddVertices n 0} ≃
          {b : BinaryTree Unit // b.numNodes = (n - 1) / 2},
        ∀ t, t.val = binaryStem (e t).val) ∧
      {t ∈ trees n | countVector t = oddVertices n 0}.ncard = catalan ((n - 1) / 2)) ∧
    (Even n → ∀ t ∈ trees n, ¬ MinimalBranching t ∧
      (countVector t = evenVertices n 1 ↔ OneInternalLoop t) ∧
      (countVector t = evenVertices n 0 ↔ OneFourWayLoop t) ∧
      (countVector t = evenVertices n 2 ↔ TwoExteriorHelices t)) ∧
    (∀ θ : ℝ × ℝ × ℝ, ∀ t ∈ trees n, θ ≠ 0 →
      countVector t ∈ interior (rnaPolytope n) → ¬ Optimal n θ t) ∧
    (∀ F ∈ faces n, ∀ θ ∈ faceNormalCone n F, ∀ t ∈ trees n,
      countVector t ∈ intrinsicInterior ℝ F → Optimal n θ t) ∧
    (∀ θ : ℝ × ℝ × ℝ, ∃! F : Set (ℝ × ℝ × ℝ),
      F ∈ faces n ∧ θ ∈ intrinsicInterior ℝ (faceNormalCone n F) ∧
        F = {x ∈ rnaPolytope n | ∀ y ∈ rnaPolytope n, dot θ x ≤ dot θ y} ∧
        ∀ t ∈ trees n, Optimal n θ t ↔ countVector t ∈ F) ∧
    (∀ θ : ℝ × ℝ × ℝ, Generic n θ → ∃ v ∈ vertices n,
      (∀ t ∈ trees n, Optimal n θ t ↔ countVector t = v) ∧
      ∃ t ∈ trees n, countVector t = v)

end

end WantedExt.Biology.RNABranchingPolytopeWanted
