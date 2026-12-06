/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.W.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Basic

/-! # The RNA branching polytope and its normal fan -/

@[expose] public section

namespace WantedExt.Biology.RNABranchingPolytopeWanted

open scoped BigOperators

noncomputable section

/-- An unlabelled rooted plane tree; the children are ordered by `Fin k`. -/
abbrev PlaneTree := WType (fun k : ℕ => Fin k)

/-- The exterior loop's number of helices. -/
def rootDegree : PlaneTree → ℕ
  | .mk k _ => k

/-- Helices are edges, including the edges incident to the exterior loop. -/
def edges : PlaneTree → ℕ
  | .mk k f => ∑ i : Fin k, (1 + edges (f i))

/-- Number of vertices with `k` children, including the root. -/
def degreeCount (k : ℕ) : PlaneTree → ℕ
  | .mk r f => (if r = k then 1 else 0) + ∑ i : Fin r, degreeCount k (f i)

/-- Number of non-root loops with `k + 1` helices. -/
def loops (k : ℕ) : PlaneTree → ℕ
  | .mk r f => ∑ i : Fin r, degreeCount k (f i)

abbrev CountSpace := Fin 3 → ℝ

def countVector (t : PlaneTree) : CountSpace :=
  ![(rootDegree t : ℝ), (loops 0 t : ℝ), (loops 1 t : ℝ)]

def trees (n : ℕ) : Set PlaneTree := {t | edges t = n}

/-- Realized triples, rather than an a priori list of candidate vertices. -/
def realizedCounts (n : ℕ) : Set CountSpace := countVector '' trees n

def polytope (n : ℕ) : Set CountSpace := convexHull ℝ (realizedCounts n)

/-- Reduced branching energy, with the additive term fixed by `n` omitted. -/
def energy (θ x : CountSpace) : ℝ := ∑ i, θ i * x i

/-- The two count-dependent sums in the linear multibranch-loop energy. -/
def branchingContribution (n : ℕ) (α β : ℝ) (t : PlaneTree) : ℝ :=
  α * (∑ k ∈ Finset.Icc 2 n, (loops k t : ℝ)) +
    β * (∑ k ∈ Finset.Icc 2 n, ((k : ℝ) - 1) * loops k t)

def oddVertices (n : ℕ) : Fin 4 → CountSpace :=
  ![![1, ((n : ℝ) + 1) / 2, 0], ![1, (n : ℝ) - 1, 0],
    ![1, 1, (n : ℝ) - 1], ![(n : ℝ), (n : ℝ), 0]]

def evenVertices (n : ℕ) : Fin 6 → CountSpace :=
  ![![1, ((n : ℝ) + 2) / 2, 0], ![1, (n : ℝ) / 2, 1],
    ![2, ((n : ℝ) + 2) / 2, 0], ![1, (n : ℝ) - 1, 0],
    ![1, 1, (n : ℝ) - 1], ![(n : ℝ), (n : ℝ), 0]]

def vertices (n : ℕ) : Set CountSpace :=
  if Even n then Set.range (evenVertices n) else Set.range (oddVertices n)

/-- Inward normals, appropriate for energy minimization. -/
def normals (n : ℕ) : Fin 5 → CountSpace :=
  ![![1, 0, 0], ![0, 0, 1], ![-1, 2, 1],
    ![1, 1 - (n : ℝ), 2 - (n : ℝ)], ![0, 1, 1]]

def bounds (n : ℕ) : Fin 5 → ℝ :=
  ![1, 0, (n : ℝ), 2 * (n : ℝ) - (n : ℝ) ^ 2, ((n : ℝ) + 2) / 2]

def facetIndices (n : ℕ) : Finset (Fin 5) :=
  if Even n then Finset.univ else {0, 1, 2, 3}

def facet (n : ℕ) (i : Fin 5) : Set CountSpace :=
  {x ∈ polytope n | energy (normals n i) x = bounds n i}

/-- All nonempty faces, including the whole polytope. -/
def faces (n : ℕ) : Set (Set CountSpace) :=
  {F | F.Nonempty ∧ IsExposed ℝ (polytope n) F}

def facets (n : ℕ) : Set (Set CountSpace) :=
  {F ∈ faces n | Module.finrank ℝ (affineSpan ℝ F).direction = 2}

/-- The minimization normal cone of a face. -/
def normalCone (n : ℕ) (F : Set CountSpace) : Set CountSpace :=
  {θ | ∀ x ∈ F, ∀ y ∈ polytope n, energy θ x ≤ energy θ y}

def normalFan (n : ℕ) : Set (Set CountSpace) := normalCone n '' faces n

/-- Include zero, since `ConvexCone.hull` itself need not be pointed. -/
def generatedCone (S : Set CountSpace) : Set CountSpace :=
  (ConvexCone.hull ℝ (insert 0 S) : Set CountSpace)

def fanRays (n : ℕ) : Set (Set CountSpace) :=
  {C ∈ normalFan n | Module.finrank ℝ (Submodule.span ℝ C) = 1}

/-- The normals of exactly the facets containing this face. -/
def incidentNormals (n : ℕ) (F : Set CountSpace) : Set CountSpace :=
  {v | ∃ i ∈ facetIndices n, F ⊆ facet n i ∧ v = normals n i}

def latticePoints (S : Set CountSpace) : Set CountSpace :=
  {x ∈ S | ∀ i, ∃ z : ℤ, x i = (z : ℝ)}

def distinguishedFacet (n : ℕ) : Set CountSpace :=
  convexHull ℝ {![1, 1, (n : ℝ) - 1], ![1, (n : ℝ) - 1, 0],
    ![(n : ℝ), (n : ℝ), 0]}

def leaf : PlaneTree := .mk 0 Fin.elim0

def star (n : ℕ) : PlaneTree := .mk n (fun _ => leaf)

def path : ℕ → PlaneTree
  | 0 => leaf
  | n + 1 => .mk 1 (fun _ => path n)

/-- One exterior stem ending at a loop incident to `n` helices. -/
def singleMultiloop (n : ℕ) : PlaneTree := .mk 1 (fun _ => star (n - 1))

/-- Full binary trees, including their leaves, embedded as plane trees. -/
def binaryTree : BinaryTree Unit → PlaneTree
  | .nil => leaf
  | .node _ l r => .mk 2 ![binaryTree l, binaryTree r]

def binaryStem (b : BinaryTree Unit) : PlaneTree := .mk 1 (fun _ => binaryTree b)

/-- No internal loops, only 3-way multiloops, and one exterior helix. -/
def MinimalBranching (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ loops 1 t = 0 ∧ ∀ k, 3 ≤ k → loops k t = 0

/-- One internal loop or bulge; all multiloops remain 3-way. -/
def OneInternalLoop (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ loops 1 t = 1 ∧ ∀ k, 3 ≤ k → loops k t = 0

/-- One 4-way multiloop; all other multiloops are 3-way. -/
def OneFourWayLoop (t : PlaneTree) : Prop :=
  rootDegree t = 1 ∧ loops 1 t = 0 ∧ loops 3 t = 1 ∧
    ∀ k, 4 ≤ k → loops k t = 0

/-- Two exterior helices, no internal loops, and only 3-way multiloops. -/
def TwoExteriorHelices (t : PlaneTree) : Prop :=
  rootDegree t = 2 ∧ loops 1 t = 0 ∧ ∀ k, 3 ≤ k → loops k t = 0

def Optimal (n : ℕ) (θ : CountSpace) (t : PlaneTree) : Prop :=
  t ∈ trees n ∧ ∀ u ∈ trees n, energy θ (countVector t) ≤ energy θ (countVector u)

/-- Parameters outside the finitely many hyperplanes equating two distinct vertex energies. -/
def Generic (n : ℕ) (θ : CountSpace) : Prop :=
  ∀ v ∈ vertices n, ∀ w ∈ vertices n, v ≠ w → energy θ v ≠ energy θ w

/-- The RNA branching polytope theorem for ordered rooted trees with `n ≥ 5` edges.
The root is the exterior loop; non-root vertices with zero, one, or at least two children
are hairpins, internal loops or bulges, and multibranch loops, respectively.

The two loop-count identities give the affine reduction of the count-dependent branching
energy to `energy θ (countVector t)`, up to an additive term fixed by `n`.
The conclusions give the odd tetrahedron and even six-vertex polytope, their facets and
inward normal fans, relative-interior and boundary lattice counts, tree realizations,
vertex interpretations, full-binary/Catalan correspondence, and optimal branching types.
Faces are nonempty exposed faces (all faces of a polytope are exposed); normal cones use
minimization. Facet interiors are relative interiors. Generic parameters exclude vertex
energy ties. Finiteness of fixed-size plane trees is made explicit for the counting claims.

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
      (∑ k ∈ Finset.Icc 2 n, (loops k t : ℤ)) =
        (n : ℤ) - loops 0 t - loops 1 t ∧
      (∑ k ∈ Finset.Icc 2 n, ((k : ℤ) - 1) * loops k t) =
        (loops 0 t : ℤ) - rootDegree t) ∧
    (∀ α β : ℝ, ∀ t ∈ trees n,
      branchingContribution n α β t = α * (n : ℝ) +
        energy ![-β, β - α, -α] (countVector t)) ∧
    (Odd n → polytope n = convexHull ℝ (Set.range (oddVertices n)) ∧
      (polytope n).extremePoints ℝ = Set.range (oddVertices n) ∧
      AffineIndependent ℝ (oddVertices n)) ∧
    (Even n → polytope n = convexHull ℝ (Set.range (evenVertices n)) ∧
      (polytope n).extremePoints ℝ = Set.range (evenVertices n)) ∧
    (polytope n = {x | -(x 0) + 2 * x 1 + x 2 ≥ (n : ℝ) ∧ x 0 ≥ 1 ∧
      x 0 + (1 - (n : ℝ)) * x 1 + (2 - (n : ℝ)) * x 2 ≥
        2 * (n : ℝ) - (n : ℝ) ^ 2 ∧
      x 2 ≥ 0 ∧ (Even n → x 1 + x 2 ≥ ((n : ℝ) + 2) / 2)}) ∧
    (facets n = facet n '' (facetIndices n : Set (Fin 5))) ∧
    (fanRays n = {C | ∃ i ∈ facetIndices n, C = generatedCone {normals n i}}) ∧
    (∀ F ∈ faces n, normalCone n F = generatedCone (incidentNormals n F)) ∧
    (distinguishedFacet n = facet n 3 ∧
      latticePoints (intrinsicInterior ℝ (distinguishedFacet n)) = ∅) ∧
    (Odd n →
      (∀ F ∈ facets n, F ≠ distinguishedFacet n →
        (latticePoints (intrinsicInterior ℝ F)).Finite ∧
        ((latticePoints (intrinsicInterior ℝ F)).ncard : ℚ) = ((n : ℚ) - 3) ^ 2 / 4) ∧
      (latticePoints (intrinsicFrontier ℝ (polytope n))).Finite ∧
      ((latticePoints (intrinsicFrontier ℝ (polytope n))).ncard : ℚ) =
        (3 * (n : ℚ) ^ 2 - 8 * (n : ℚ) + 13) / 4 ∧
      latticePoints (intrinsicFrontier ℝ (polytope n)) ⊆ realizedCounts n) ∧
    (∀ t ∈ trees n,
      (countVector t = ![(n : ℝ), (n : ℝ), 0] ↔ t = star n) ∧
      (countVector t = ![1, 1, (n : ℝ) - 1] ↔ t = path n) ∧
      (countVector t = ![1, (n : ℝ) - 1, 0] ↔ t = singleMultiloop n)) ∧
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
    (∀ θ : CountSpace, ∀ t ∈ trees n, θ ≠ 0 →
      countVector t ∈ interior (polytope n) → ¬ Optimal n θ t) ∧
    (∀ F ∈ faces n, ∀ θ ∈ normalCone n F, ∀ t ∈ trees n,
      countVector t ∈ intrinsicInterior ℝ F → Optimal n θ t) ∧
    (∀ θ : CountSpace, ∃! F : Set CountSpace,
      F ∈ faces n ∧ θ ∈ intrinsicInterior ℝ (normalCone n F) ∧
        F = {x ∈ polytope n | ∀ y ∈ polytope n, energy θ x ≤ energy θ y} ∧
        ∀ t ∈ trees n, Optimal n θ t ↔ countVector t ∈ F) ∧
    (∀ θ : CountSpace, Generic n θ → ∃ v ∈ vertices n,
      (∀ t ∈ trees n, Optimal n θ t ↔ countVector t = v) ∧
      ∃ t ∈ trees n, countVector t = v)

end

end WantedExt.Biology.RNABranchingPolytopeWanted
