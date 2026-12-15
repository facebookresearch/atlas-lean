/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.RNABranchingPolytope
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Set.Finite.List

/-! # The RNA branching polytope and its normal fan

The model (plane trees, edge counts, the loop counts `nonRootCount`, the count vector, the
polytope `rnaPolytope` and the trees `starTree`, `pathTree`, `broomTree`) is the proved model
`Domains.Biology.ComputationalBiology.RNABranchingPolytope`. This module adds the face,
normal-fan and branching-type notions and proves the full description of the polytope and its
normal fan.

## Main results

* `branchingPolytope_description`: the description of the RNA branching polytope, its facets,
  its normal fan, its lattice points and its optimal trees.

## Implementation notes

Each vertex lies on exactly three facets whose normals are linearly independent; the vertex
normal cones of the proved model then give the normal cone of every face. Relative interiors
are computed through affine equivalences with products of half-lines and points, and the
lattice counts come from the open triangles of the proved model.
-/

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
`(1, 0, 0)`, `(0, 0, 1)`, `(-1, 2, 1)`, `(1, 1 - n, 2 - n)` and `(0, 1, 1)`. -/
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

private lemma finite_size_le (m : ℕ) : {t : PlaneTree | t.size ≤ m}.Finite := by
  induction m with
  | zero =>
    refine Set.finite_empty.subset fun t ht => ?_
    have := Cslib.Algorithms.Lean.EulerTourTree.Tree.size_pos t
    simp only [Set.mem_ofPred_eq] at ht
    omega
  | succ m ih =>
    have hL : {l : List {t : PlaneTree // t.size ≤ m} | l.length ≤ m}.Finite := by
      have : Finite {t : PlaneTree // t.size ≤ m} := ih.to_subtype
      exact List.finite_length_le _ m
    refine ((hL.image (List.map Subtype.val)).image (fun cs =>
      (Cslib.Algorithms.Lean.EulerTourTree.Tree.node () cs : PlaneTree))).subset ?_
    rintro ⟨_, cs⟩ ht
    simp only [Set.mem_ofPred_eq, Cslib.Algorithms.Lean.EulerTourTree.Tree.size] at ht
    have hmem : ∀ c ∈ cs, c.size ≤ m := by
      intro c hc
      have := List.le_sum_of_mem
        (List.mem_map_of_mem (f := Cslib.Algorithms.Lean.EulerTourTree.Tree.size) hc)
      omega
    have hlen : cs.length ≤ m := by
      have h1 : cs.length ≤ (cs.map Cslib.Algorithms.Lean.EulerTourTree.Tree.size).sum := by
        have := List.length_le_sum_of_one_le
          (cs.map Cslib.Algorithms.Lean.EulerTourTree.Tree.size) (by
          intro x hx
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
          exact Cslib.Algorithms.Lean.EulerTourTree.Tree.size_pos c)
        simpa using this
      omega
    refine ⟨cs, ⟨cs.attach.map (fun c => ⟨c.1, hmem c.1 c.2⟩), ?_, ?_⟩, rfl⟩
    · simp [hlen]
    · simp [List.map_map, Function.comp_def]

private theorem trees_finite (n : ℕ) : (trees n).Finite := by
  refine (finite_size_le (n + 1)).subset ?_
  intro t ht
  simp only [trees, numEdges, Set.mem_ofPred_eq] at ht ⊢
  omega

private theorem sum_nonRootCount_int {n : ℕ} {t : PlaneTree} (ht : t ∈ trees n) :
    (∑ k ∈ Finset.Icc 2 n, (nonRootCount k t : ℤ)) =
      (n : ℤ) - nonRootCount 0 t - nonRootCount 1 t := by
  have h := sum_nonRootCount_add t
  simp only [trees, Set.mem_ofPred_eq] at ht
  rw [ht] at h
  have h' : ((∑ k ∈ Finset.Icc 2 n, nonRootCount k t : ℕ) : ℤ) + nonRootCount 0 t +
      nonRootCount 1 t = n := by exact_mod_cast h
  push_cast at h'
  linarith

private theorem sum_pred_mul_nonRootCount_int {n : ℕ} {t : PlaneTree} (ht : t ∈ trees n) :
    (∑ k ∈ Finset.Icc 2 n, ((k : ℤ) - 1) * nonRootCount k t) =
      (nonRootCount 0 t : ℤ) - rootDegree t := by
  have h := sum_pred_mul_nonRootCount_add t
  simp only [trees, Set.mem_ofPred_eq] at ht
  rw [ht] at h
  have h' : ((∑ k ∈ Finset.Icc 2 n, (k - 1) * nonRootCount k t : ℕ) : ℤ) + rootDegree t =
      nonRootCount 0 t := by exact_mod_cast h
  push_cast at h'
  have hc : ∑ k ∈ Finset.Icc 2 n, (((k - 1 : ℕ) : ℤ) * nonRootCount k t) =
      ∑ k ∈ Finset.Icc 2 n, ((k : ℤ) - 1) * nonRootCount k t := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have : 1 ≤ k := by simp at hk; omega
    push_cast [this]
    ring
  linarith

private theorem branchingContribution_eq {n : ℕ} (α β : ℝ) {t : PlaneTree} (ht : t ∈ trees n) :
    branchingContribution n α β t = α * (n : ℝ) + dot (-β, β - α, -α) (countVector t) := by
  have h1 := sum_nonRootCount_int ht
  have h2 := sum_pred_mul_nonRootCount_int ht
  have h1' : (∑ k ∈ Finset.Icc 2 n, (nonRootCount k t : ℝ)) =
      (n : ℝ) - nonRootCount 0 t - nonRootCount 1 t := by exact_mod_cast h1
  have h2' : (∑ k ∈ Finset.Icc 2 n, ((k : ℝ) - 1) * nonRootCount k t) =
      (nonRootCount 0 t : ℝ) - rootDegree t := by exact_mod_cast h2
  simp only [branchingContribution, h1', h2', dot, countVector]
  ring

private theorem rnaPolytope_eq_halfspaces {n : ℕ} (hn : 5 ≤ n) :
    rnaPolytope n = {x | -x.1 + 2 * x.2.1 + x.2.2 ≥ (n : ℝ) ∧ x.1 ≥ 1 ∧
      x.1 + (1 - (n : ℝ)) * x.2.1 + (2 - (n : ℝ)) * x.2.2 ≥ 2 * (n : ℝ) - (n : ℝ) ^ 2 ∧
      x.2.2 ≥ 0 ∧ (Even n → x.2.1 + x.2.2 ≥ ((n : ℝ) + 2) / 2)} := by
  rw [rnaPolytope_eq_branchingInequalities hn]
  rfl

private theorem countVector_mem_rnaPolytope {n : ℕ} {t : PlaneTree} (ht : t ∈ trees n) :
    countVector t ∈ rnaPolytope n :=
  subset_convexHull ℝ _ ⟨t, ht, rfl⟩

private theorem special_trees {n : ℕ} (hn : 5 ≤ n) {t : PlaneTree} (ht : t ∈ trees n) :
    (countVector t = ((n : ℝ), (n : ℝ), 0) ↔ t = starTree n) ∧
    (countVector t = (1, 1, (n : ℝ) - 1) ↔ t = pathTree n) ∧
    (countVector t = (1, (n : ℝ) - 1, 0) ↔ t = broomTree n) := by
  simp only [trees, Set.mem_ofPred_eq] at ht
  have hs := trees_eq_starTree n
  have hp := trees_eq_pathTree (n := n) (by omega)
  have hb := trees_eq_broomTree (n := n) (by omega)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : t ∈ ({starTree n} : Set PlaneTree) := hs ▸ ⟨ht, h⟩
    simpa using this
  · have : starTree n ∈ {t : PlaneTree | numEdges t = n ∧
        countVector t = ((n : ℝ), (n : ℝ), (0 : ℝ))} := hs ▸ rfl
    exact h ▸ this.2
  · have : t ∈ ({pathTree n} : Set PlaneTree) := hp ▸ ⟨ht, h⟩
    simpa using this
  · have : pathTree n ∈ {t : PlaneTree | numEdges t = n ∧
        countVector t = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)} := hp ▸ rfl
    exact h ▸ this.2
  · have : t ∈ ({broomTree n} : Set PlaneTree) := hb ▸ ⟨ht, h⟩
    simpa using this
  · have : broomTree n ∈ {t : PlaneTree | numEdges t = n ∧
        countVector t = ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ))} := hb ▸ rfl
    exact h ▸ this.2

private theorem not_optimal_of_mem_interior {n : ℕ} {θ : ℝ × ℝ × ℝ} {t : PlaneTree} (hθ : θ ≠ 0)
    (hint : countVector t ∈ interior (rnaPolytope n)) : ¬ Optimal n θ t := by
  rintro ⟨-, hopt⟩
  obtain ⟨t', ht', hlt⟩ := exists_lt_of_mem_interior hint hθ
  exact absurd (hopt t' ht') (not_le.mpr hlt)

private theorem optimal_of_mem_intrinsicInterior {n : ℕ} {F : Set (ℝ × ℝ × ℝ)} {θ : ℝ × ℝ × ℝ}
    (hθ : θ ∈ faceNormalCone n F) {t : PlaneTree} (ht : t ∈ trees n)
    (hF : countVector t ∈ intrinsicInterior ℝ F) : Optimal n θ t :=
  ⟨ht, fun _ hu => hθ _ (intrinsicInterior_subset hF) _ (countVector_mem_rnaPolytope hu)⟩

private lemma size_binaryTree (b : BinaryTree Unit) :
    (binaryTree b).size = 2 * b.numNodes + 1 := by
  induction b with
  | nil => simp [binaryTree, leaf, Cslib.Algorithms.Lean.EulerTourTree.Tree.size,
    BinaryTree.numNodes]
  | node _ l r ihl ihr =>
    simp only [binaryTree, Cslib.Algorithms.Lean.EulerTourTree.Tree.size, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, ihl, ihr, BinaryTree.numNodes] at *
    omega

private lemma numV_binaryTree (k : ℕ) (b : BinaryTree Unit) :
    numVerticesWithChildren k (binaryTree b) =
      (if k = 0 then b.numNodes + 1 else 0) + (if k = 2 then b.numNodes else 0) := by
  induction b with
  | nil =>
    simp only [binaryTree, leaf, numVerticesWithChildren, List.length_nil, List.map_nil,
      List.sum_nil, BinaryTree.numNodes]
    split_ifs <;> omega
  | node _ l r ihl ihr =>
    simp only [binaryTree, numVerticesWithChildren, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BinaryTree.numNodes] at *
    rw [ihl, ihr]
    split_ifs <;> omega

private lemma binaryTree_injective : Function.Injective binaryTree := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | node _ l r => simp [binaryTree, leaf] at h
  | node x l r ihl ihr =>
    intro b h
    cases b with
    | nil => simp [binaryTree, leaf] at h
    | node y l' r' =>
      simp only [binaryTree, Cslib.Algorithms.Lean.EulerTourTree.Tree.node.injEq, List.cons.injEq,
        and_true, true_and] at h
      rw [ihl h.1, ihr h.2]

private lemma le_numV_of_mem {k : ℕ} {u : Unit} {cs : List PlaneTree} {c : PlaneTree}
    (hc : c ∈ cs) : numVerticesWithChildren k c ≤
      numVerticesWithChildren k (.node u cs) := by
  simp only [numVerticesWithChildren]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := numVerticesWithChildren k) hc)
  omega

private lemma exists_binaryTree {c : PlaneTree} (h1 : numVerticesWithChildren 1 c = 0)
    (h3 : ∀ k, 3 ≤ k → numVerticesWithChildren k c = 0) : ∃ b, binaryTree b = c := by
  induction c using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node u cs ih =>
    have hch : ∀ x ∈ cs, ∃ b, binaryTree b = x := fun x hx =>
      ih x hx (Nat.eq_zero_of_le_zero (h1 ▸ le_numV_of_mem hx))
        (fun k hk => Nat.eq_zero_of_le_zero ((h3 k hk) ▸ le_numV_of_mem hx))
    have hlen : cs.length = 0 ∨ cs.length = 2 := by
      have e1 := h1
      simp only [numVerticesWithChildren] at e1
      rcases Nat.lt_or_ge cs.length 3 with h | h
      · have : cs.length ≠ 1 := by intro h'; simp [h'] at e1
        omega
      · exfalso
        have e3 := h3 cs.length h
        simp [numVerticesWithChildren] at e3
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact ⟨.nil, by cases u; rfl⟩
    · simp at hlen
    · obtain ⟨bx, hx⟩ := hch x (by simp)
      obtain ⟨by', hy⟩ := hch y (by simp)
      exact ⟨.node () bx by', by cases u; rw [binaryTree, hx, hy]⟩
    · simp at hlen

private lemma binaryStem_stats (b : BinaryTree Unit) :
    numEdges (binaryStem b) = 2 * b.numNodes + 1 ∧ rootDegree (binaryStem b) = 1 ∧
      nonRootCount 0 (binaryStem b) = b.numNodes + 1 ∧ nonRootCount 1 (binaryStem b) = 0 ∧
      ∀ k, 3 ≤ k → nonRootCount k (binaryStem b) = 0 := by
  refine ⟨?_, rfl, ?_, ?_, fun k hk => ?_⟩
  · simp only [numEdges, binaryStem, Cslib.Algorithms.Lean.EulerTourTree.Tree.size, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, size_binaryTree]
    omega
  · simp [nonRootCount, binaryStem, numV_binaryTree]
  · simp [nonRootCount, binaryStem, numV_binaryTree]
  · simp only [nonRootCount, binaryStem, Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, numV_binaryTree]
    split_ifs <;> omega

/-! ### Sums of loop counts that vanish from degree three on -/

private lemma sum_Icc_of_ge_three {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℤ) (d : ℕ → ℕ)
    (h : ∀ k, 4 ≤ k → d k = 0) :
    ∑ k ∈ Finset.Icc 2 n, f k * d k = f 2 * d 2 + f 3 * d 3 := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ Finset.Icc 2 n := by
    intro k hk; simp at hk ⊢; omega
  rw [← Finset.sum_subset hsub (fun k hk hk' => by
    simp at hk hk'
    rw [h k (by omega)]; simp)]
  rw [Finset.sum_pair (by norm_num)]

private lemma counts_int {n : ℕ} (hn : 5 ≤ n) {t : PlaneTree} (ht : t ∈ trees n)
    (h4 : ∀ k, 4 ≤ k → nonRootCount k t = 0) :
    (nonRootCount 2 t : ℤ) + nonRootCount 3 t = n - nonRootCount 0 t - nonRootCount 1 t ∧
    (nonRootCount 2 t : ℤ) + 2 * nonRootCount 3 t = nonRootCount 0 t - rootDegree t := by
  have e1 := sum_nonRootCount_int ht
  have e2 := sum_pred_mul_nonRootCount_int ht
  have s1 := sum_Icc_of_ge_three (n := n) (by omega) (fun _ => 1) (nonRootCount · t) h4
  have s2 := sum_Icc_of_ge_three (n := n) (by omega) (fun k => (k : ℤ) - 1) (nonRootCount · t) h4
  simp only [one_mul] at s1
  push_cast at s2
  rw [s1] at e1
  rw [s2] at e2
  constructor <;> linarith

private lemma cv_iff {t : PlaneTree} {a b c : ℝ} :
    countVector t = (a, b, c) ↔
      (rootDegree t : ℝ) = a ∧ (nonRootCount 0 t : ℝ) = b ∧ (nonRootCount 1 t : ℝ) = c := by
  simp [countVector, Prod.ext_iff]

private theorem minimal_iff_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {t : PlaneTree}
    (ht : t ∈ trees n) :
    countVector t = oddVertices n 0 ↔ MinimalBranching t := by
  have ht' : numEdges t = n := ht
  simp only [oddVertices, Matrix.cons_val_zero]
  constructor
  · intro hc
    obtain ⟨-, h3⟩ := nonRootCount_of_minimal_odd ho ht' hc
    obtain ⟨hr, -, h1⟩ := cv_iff.mp hc
    exact ⟨by exact_mod_cast hr, by exact_mod_cast h1, h3⟩
  · rintro ⟨hr, h1, h3⟩
    have h4 : ∀ k, 4 ≤ k → nonRootCount k t = 0 := fun k hk => h3 k (by omega)
    obtain ⟨e1, e2⟩ := counts_int hn ht h4
    simp only [h3 3 le_rfl, hr, h1] at e1 e2
    push_cast at e1 e2
    have hd : (nonRootCount 0 t : ℝ) = ((n : ℝ) + 1) / 2 := by
      have : (2 * nonRootCount 0 t : ℤ) = n + 1 := by linarith
      have : (2 * nonRootCount 0 t : ℝ) = n + 1 := by exact_mod_cast this
      linarith
    exact cv_iff.mpr ⟨by rw [hr]; norm_num, hd, by rw [h1]; norm_num⟩

private theorem not_minimal_of_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) {t : PlaneTree}
    (ht : t ∈ trees n) : ¬ MinimalBranching t := by
  rintro ⟨hr, h1, h3⟩
  have h4 : ∀ k, 4 ≤ k → nonRootCount k t = 0 := fun k hk => h3 k (by omega)
  obtain ⟨e1, e2⟩ := counts_int hn ht h4
  simp only [h3 3 le_rfl, hr, h1] at e1 e2
  push_cast at e1 e2
  obtain ⟨m, rfl⟩ := he
  have : (2 * nonRootCount 0 t : ℤ) = 2 * m + 1 := by push_cast at e1 e2 ⊢; linarith
  omega

private theorem even_vertex_trees {n : ℕ} (hn : 5 ≤ n) (he : Even n) {t : PlaneTree}
    (ht : t ∈ trees n) :
    (countVector t = evenVertices n 1 ↔ OneInternalLoop t) ∧
    (countVector t = evenVertices n 0 ↔ OneFourWayLoop t) ∧
    (countVector t = evenVertices n 2 ↔ TwoExteriorHelices t) := by
  have ht' : numEdges t = n := ht
  simp only [evenVertices, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine ⟨⟨fun hc => ?_, fun ⟨hr, h1, h3⟩ => ?_⟩, ⟨fun hc => ?_, fun ⟨hr, h1, h3, h4⟩ => ?_⟩,
    ⟨fun hc => ?_, fun ⟨hr, h1, h3⟩ => ?_⟩⟩
  · obtain ⟨-, h3⟩ := nonRootCount_of_nearMinimal_even he ht' (Or.inl hc)
    obtain ⟨hr, -, h1⟩ := cv_iff.mp hc
    exact ⟨by exact_mod_cast hr, by exact_mod_cast h1, h3⟩
  · obtain ⟨e1, e2⟩ := counts_int hn ht (fun k hk => h3 k (by omega))
    simp only [h3 3 le_rfl, hr, h1] at e1 e2
    push_cast at e1 e2
    have : (2 * nonRootCount 0 t : ℤ) = n := by linarith
    have : (2 * nonRootCount 0 t : ℝ) = n := by exact_mod_cast this
    exact cv_iff.mpr ⟨by rw [hr]; norm_num, by linarith, by rw [h1]; norm_num⟩
  · obtain ⟨-, h3, h4⟩ := nonRootCount_of_fourWay_even (by omega) he ht' hc
    obtain ⟨hr, -, h1⟩ := cv_iff.mp hc
    exact ⟨by exact_mod_cast hr, by exact_mod_cast h1, h3, h4⟩
  · obtain ⟨e1, e2⟩ := counts_int hn ht h4
    simp only [h3, hr, h1] at e1 e2
    push_cast at e1 e2
    have : (2 * nonRootCount 0 t : ℤ) = n + 2 := by linarith
    have : (2 * nonRootCount 0 t : ℝ) = n + 2 := by exact_mod_cast this
    exact cv_iff.mpr ⟨by rw [hr]; norm_num, by linarith, by rw [h1]; norm_num⟩
  · obtain ⟨-, h3⟩ := nonRootCount_of_nearMinimal_even he ht' (Or.inr hc)
    obtain ⟨hr, -, h1⟩ := cv_iff.mp hc
    exact ⟨by exact_mod_cast hr, by exact_mod_cast h1, h3⟩
  · obtain ⟨e1, e2⟩ := counts_int hn ht (fun k hk => h3 k (by omega))
    simp only [h3 3 le_rfl, hr, h1] at e1 e2
    push_cast at e1 e2
    have : (2 * nonRootCount 0 t : ℤ) = n + 2 := by linarith
    have : (2 * nonRootCount 0 t : ℝ) = n + 2 := by exact_mod_cast this
    exact cv_iff.mpr ⟨by rw [hr]; norm_num, by linarith, by rw [h1]; norm_num⟩

private lemma binaryStem_mem {n : ℕ} (ho : Odd n) {b : BinaryTree Unit}
    (hb : b.numNodes = (n - 1) / 2) :
    binaryStem b ∈ trees n ∧ countVector (binaryStem b) = oddVertices n 0 := by
  obtain ⟨e, r, z, o, -⟩ := binaryStem_stats b
  obtain ⟨m, rfl⟩ := ho
  have hb' : b.numNodes = m := by rw [hb]; omega
  refine ⟨show numEdges _ = _ by omega, ?_⟩
  simp only [oddVertices, Matrix.cons_val_zero]
  refine cv_iff.mpr ⟨by rw [r]; norm_num, by rw [z, hb']; push_cast; ring, by rw [o]; norm_num⟩

private lemma eq_binaryStem {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {t : PlaneTree}
    (ht : t ∈ trees n) (hc : countVector t = oddVertices n 0) :
    ∃ b : BinaryTree Unit, b.numNodes = (n - 1) / 2 ∧ t = binaryStem b := by
  obtain ⟨hr, h1, h3⟩ := (minimal_iff_odd hn ho ht).mp hc
  obtain ⟨u, cs⟩ := t
  simp only [rootDegree, Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node] at hr
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hr
  have hsum : ∀ k, nonRootCount k (.node u [c]) = numVerticesWithChildren k c := by
    intro k; simp [nonRootCount]
  obtain ⟨b, rfl⟩ := exists_binaryTree (by rw [← hsum]; exact h1)
    (fun k hk => by rw [← hsum]; exact h3 k hk)
  refine ⟨b, ?_, by cases u; rfl⟩
  have ht' : numEdges (binaryStem b) = n := by cases u; exact ht
  rw [(binaryStem_stats b).1] at ht'
  omega

private theorem minimal_trees_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (∃ e : {t : PlaneTree // t ∈ trees n ∧ countVector t = oddVertices n 0} ≃
        {b : BinaryTree Unit // b.numNodes = (n - 1) / 2},
      ∀ t, t.val = binaryStem (e t).val) ∧
    {t ∈ trees n | countVector t = oddVertices n 0}.ncard = catalan ((n - 1) / 2) := by
  refine ⟨?_, ?_⟩
  · let g : {b : BinaryTree Unit // b.numNodes = (n - 1) / 2} →
        {t : PlaneTree // t ∈ trees n ∧ countVector t = oddVertices n 0} :=
      fun b => ⟨binaryStem b.val, binaryStem_mem ho b.2⟩
    have hg : Function.Bijective g := by
      refine ⟨fun a b h => ?_, fun t => ?_⟩
      · have h' : binaryStem a.val = binaryStem b.val := congrArg Subtype.val h
        simp only [binaryStem, Cslib.Algorithms.Lean.EulerTourTree.Tree.node.injEq,
          List.cons.injEq, and_true, true_and] at h'
        exact Subtype.ext (binaryTree_injective h')
      · obtain ⟨b, hb, he⟩ := eq_binaryStem hn ho t.2.1 t.2.2
        exact ⟨⟨b, hb⟩, Subtype.ext he.symm⟩
    refine ⟨(Equiv.ofBijective g hg).symm, fun t => ?_⟩
    have := (Equiv.ofBijective g hg).apply_symm_apply t
    exact (congrArg Subtype.val this).symm
  · have hset : {t ∈ trees n | countVector t = oddVertices n 0} =
        {t | numEdges t = n ∧ countVector t = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))} := by
      ext t; simp [trees, oddVertices]
    rw [hset, ncard_trees_eq_catalan ho]

/-! ### The dot product -/

private lemma dot_add_left (u v x : ℝ × ℝ × ℝ) : dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

private lemma dot_smul_left (a : ℝ) (u x : ℝ × ℝ × ℝ) : dot (a • u) x = a * dot u x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma dot_add_right (u x y : ℝ × ℝ × ℝ) : dot u (x + y) = dot u x + dot u y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

private lemma dot_smul_right (a : ℝ) (u x : ℝ × ℝ × ℝ) : dot u (a • x) = a * dot u x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma dot_sub_right (u x y : ℝ × ℝ × ℝ) : dot u (x - y) = dot u x - dot u y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

private lemma dot_zero_left (x : ℝ × ℝ × ℝ) : dot 0 x = 0 := by simp [dot]

private lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    dot (∑ i ∈ s, f i) x = ∑ i ∈ s, dot (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih]

private lemma dot_sum_right {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ × ℝ) (u : ℝ × ℝ × ℝ) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_right, ih]

/-- The linear functional `x ↦ dot θ x`. -/
private def dotLinear (θ : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun := dot θ
  map_add' := dot_add_right θ
  map_smul' a x := by rw [dot_smul_right]; rfl

/-- The continuous linear functional `x ↦ dot θ x`. -/
private def dotCLM (θ : ℝ × ℝ × ℝ) : StrongDual ℝ (ℝ × ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap (dotLinear θ)

@[simp] private lemma dotCLM_apply (θ x : ℝ × ℝ × ℝ) : dotCLM θ x = dot θ x := rfl

private lemma eq_dot_of_strongDual (l : StrongDual ℝ (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ) :
    l x = dot (l (1, 0, 0), l (0, 1, 0), l (0, 0, 1)) x := by
  have hx : x = x.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + x.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      x.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, dot]
  ring

private lemma convex_dot_ge (θ : ℝ × ℝ × ℝ) (c : ℝ) : Convex ℝ {y : ℝ × ℝ × ℝ | c ≤ dot θ y} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, dot_add_right, dot_smul_right] at hx hy ⊢
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

/-! ### Vertices -/

/-- The vertex set as a finset. -/
private def vtxs (n : ℕ) : Finset (ℝ × ℝ × ℝ) :=
  if Even n then Finset.univ.image (evenVertices n) else Finset.univ.image (oddVertices n)

private lemma coe_vtxs (n : ℕ) : (vtxs n : Set (ℝ × ℝ × ℝ)) = vertices n := by
  unfold vtxs vertices
  split_ifs <;> simp

private lemma rnaPolytope_eq_hull {n : ℕ} (hn : 5 ≤ n) :
    rnaPolytope n = convexHull ℝ (vertices n) := by
  unfold vertices
  split_ifs with he
  · rw [rnaPolytope_eq_convexHull_of_even hn he]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      evenVertices, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false]
    tauto
  · rw [rnaPolytope_eq_convexHull_of_odd hn (Nat.not_even_iff_odd.mp he)]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      oddVertices, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    tauto

private lemma vertices_subset {n : ℕ} (hn : 5 ≤ n) : vertices n ⊆ rnaPolytope n := by
  rw [rnaPolytope_eq_hull hn]; exact subset_convexHull ℝ _

private lemma mem_rnaPolytope_iff {n : ℕ} (hn : 5 ≤ n) (x : ℝ × ℝ × ℝ) :
    x ∈ rnaPolytope n ↔ ∀ i ∈ facetIndices n, bounds n i ≤ dot (normals n i) x := by
  rw [rnaPolytope_eq_branchingInequalities hn]
  unfold facetIndices
  split_ifs with he
  · simp only [branchingInequalities, Set.mem_ofPred_eq, Finset.mem_univ, true_implies,
      Fin.forall_fin_succ, normals, bounds, dot, Matrix.cons_val_zero, Matrix.cons_val_succ, he]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
  · simp only [branchingInequalities, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, normals, bounds, dot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      he, false_implies, and_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith

private lemma exists_min_vertex {n : ℕ} (hn : 5 ≤ n) (θ : ℝ × ℝ × ℝ) :
    ∃ v ∈ vertices n, ∀ y ∈ rnaPolytope n, dot θ v ≤ dot θ y := by
  have hne : (vtxs n).Nonempty := by
    unfold vtxs; split_ifs <;> simp
  obtain ⟨v, hv, hmin⟩ := (vtxs n).exists_min_image (dot θ) hne
  refine ⟨v, coe_vtxs n ▸ hv, fun y hy => ?_⟩
  rw [rnaPolytope_eq_hull hn, ← coe_vtxs] at hy
  exact convexHull_min (fun w hw => hmin w hw) (convex_dot_ge θ (dot θ v)) hy

/-- The set of minimizers of `dot θ` on the polytope. -/
private def argminSet (n : ℕ) (θ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x ∈ rnaPolytope n | ∀ y ∈ rnaPolytope n, dot θ x ≤ dot θ y}

private lemma mem_faces_iff {n : ℕ} (hn : 5 ≤ n) (F : Set (ℝ × ℝ × ℝ)) :
    F ∈ faces n ↔ ∃ θ, F = argminSet n θ := by
  constructor
  · rintro ⟨hne, hexp⟩
    obtain ⟨l, hl⟩ := hexp hne
    set θl : ℝ × ℝ × ℝ := (l (1, 0, 0), l (0, 1, 0), l (0, 0, 1)) with hθl
    have hl' : ∀ z, l z = dot θl z := fun z => eq_dot_of_strongDual l z
    refine ⟨-θl, ?_⟩
    rw [hl]
    ext x
    have key : ∀ z : ℝ × ℝ × ℝ, dot (-θl) z = -dot θl z := fun z => by
      rw [show -θl = (-1 : ℝ) • θl by simp, dot_smul_left]; ring
    simp only [argminSet, Set.mem_ofPred_eq, hl', key, neg_le_neg_iff]
  · rintro ⟨θ, rfl⟩
    obtain ⟨v, hv, hmin⟩ := exists_min_vertex hn θ
    refine ⟨⟨v, vertices_subset hn hv, hmin⟩, fun _ => ⟨-dotCLM θ, ?_⟩⟩
    have hneg : ∀ z, (-dotCLM θ) z = -dot θ z := fun z => rfl
    ext x
    simp only [argminSet, Set.mem_ofPred_eq, hneg, neg_le_neg_iff]



/-- Three vectors are linearly independent in the elementary sense. -/
private def Indep3 (u v w : ℝ × ℝ × ℝ) : Prop :=
  ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- The determinant of three vectors. -/
private def det3 (u v w : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
    u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

private lemma indep3_of_det {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) : Indep3 u v w := by
  intro a b c habc
  have e1 : a * u.1 + b * v.1 + c * w.1 = 0 := by
    have := congrArg Prod.fst habc; simpa using this
  have e2 : a * u.2.1 + b * v.2.1 + c * w.2.1 = 0 := by
    have := congrArg (fun p => p.2.1) habc; simpa using this
  have e3 : a * u.2.2 + b * v.2.2 + c * w.2.2 = 0 := by
    have := congrArg (fun p => p.2.2) habc; simpa using this
  unfold det3 at h
  have ha : a * det3 u v w = 0 := by
    unfold det3
    linear_combination (v.2.1 * w.2.2 - v.2.2 * w.2.1) * e1 -
      (v.1 * w.2.2 - v.2.2 * w.1) * e2 + (v.1 * w.2.1 - v.2.1 * w.1) * e3
  have hb : b * det3 u v w = 0 := by
    unfold det3
    linear_combination (-(u.2.1 * w.2.2 - u.2.2 * w.2.1)) * e1 +
      (u.1 * w.2.2 - u.2.2 * w.1) * e2 + (-(u.1 * w.2.1 - u.2.1 * w.1)) * e3
  have hc : c * det3 u v w = 0 := by
    unfold det3
    linear_combination (u.2.1 * v.2.2 - u.2.2 * v.2.1) * e1 -
      (u.1 * v.2.2 - u.2.2 * v.1) * e2 + (u.1 * v.2.1 - u.2.1 * v.1) * e3
  have h' : det3 u v w ≠ 0 := h
  exact ⟨(mul_eq_zero.mp ha).resolve_right h', (mul_eq_zero.mp hb).resolve_right h',
    (mul_eq_zero.mp hc).resolve_right h'⟩

/-- Tightness and strictness of a vertex on a facet. -/
private def Tight (n : ℕ) (i : Fin 5) (x : ℝ × ℝ × ℝ) : Prop := dot (normals n i) x = bounds n i

private def Strict (n : ℕ) (i : Fin 5) (x : ℝ × ℝ × ℝ) : Prop := bounds n i < dot (normals n i) x

/-- The data of a vertex: its three facets, their normal cone, the strict inequalities, and
the three edges leaving it. -/
private def VertexData (n : ℕ) (v : ℝ × ℝ × ℝ) : Prop :=
  ∃ i j k : Fin 5, i ∈ facetIndices n ∧ j ∈ facetIndices n ∧ k ∈ facetIndices n ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Tight n i v ∧ Tight n j v ∧ Tight n k v ∧
    normalCone (rnaPolytope n) v = coneSpan (normals n i) (normals n j) (normals n k) ∧
    (∀ l ∈ facetIndices n, l ≠ i → l ≠ j → l ≠ k → Strict n l v) ∧
    det3 (normals n i) (normals n j) (normals n k) ≠ 0 ∧
    (∃ w ∈ vertices n, Tight n j w ∧ Tight n k w ∧ Strict n i w) ∧
    (∃ w ∈ vertices n, Tight n i w ∧ Tight n k w ∧ Strict n j w) ∧
    (∃ w ∈ vertices n, Tight n i w ∧ Tight n j w ∧ Strict n k w)

local macro "vd" : tactic => `(tactic| (
  simp only [Tight, Strict, normals, bounds, dot, oddVertices, evenVertices, det3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
  first
  | ring1
  | (norm_num; done)
  | (norm_num; nlinarith)
  | nlinarith))

local macro "fi" : tactic => `(tactic| (simp [facetIndices]))

local macro "vm" : tactic => `(tactic| (first | (simp [vertices]; done) | simp_all [vertices]))

private lemma vertexData_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    ∀ v ∈ vertices n, VertexData n v := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  obtain ⟨nco0, nco1, nco2, nco3⟩ := normalCone_rnaPolytope_of_odd hn ho
  intro v hv
  unfold vertices at hv
  rw [ite_eq_right hne] at hv
  simp only [Set.mem_range, Fin.exists_fin_succ, oddVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · -- vertex 0
    refine ⟨2, 0, 1, (by simp [facetIndices, hne]), (by simp [facetIndices, hne]),
      (by simp [facetIndices, hne]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nco0,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
      | (simp [facetIndices, hne] at hl)
  · -- vertex 1
    refine ⟨0, 3, 1, (by simp [facetIndices, hne]), (by simp [facetIndices, hne]),
      (by simp [facetIndices, hne]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nco1,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h
        nlinarith),
      ⟨oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 2
    refine ⟨2, 0, 3, (by simp [facetIndices, hne]), (by simp [facetIndices, hne]),
      (by simp [facetIndices, hne]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nco2,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 3
    refine ⟨2, 3, 1, (by simp [facetIndices, hne]), (by simp [facetIndices, hne]),
      (by simp [facetIndices, hne]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nco3,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd

private lemma vertexData_of_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) :
    ∀ v ∈ vertices n, VertexData n v := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨nce0, nce1, nce2, nce3, nce4, nce5⟩ := normalCone_rnaPolytope_of_even hn he
  intro v hv
  unfold vertices at hv
  rw [ite_eq_left he] at hv
  simp only [Set.mem_range, Fin.exists_fin_succ, evenVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · -- vertex 0
    refine ⟨0, 1, 4, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce0,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h
        nlinarith),
      ⟨evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 1
    refine ⟨2, 0, 4, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce1,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 2
    refine ⟨2, 1, 4, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce2,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 5, (by unfold vertices; rw [ite_eq_left he]; exact ⟨5, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 3
    refine ⟨0, 3, 1, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce3,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h
        nlinarith),
      ⟨evenVertices n 5, (by unfold vertices; rw [ite_eq_left he]; exact ⟨5, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 4
    refine ⟨2, 0, 3, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce4,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val,
          Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 5, (by unfold vertices; rw [ite_eq_left he]; exact ⟨5, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd
  · -- vertex 5
    refine ⟨2, 3, 1, (by simp [facetIndices, he]), (by simp [facetIndices, he]),
      (by simp [facetIndices, he]), by decide, by decide, by decide,
      by vd, by vd, by vd, by simpa [normals] using nce5,
      fun l hl h1 h2 h3 => ?_, (by
        simp only [normals, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
        intro h
        nlinarith),
      ⟨evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩), by vd, by vd,
        by vd⟩,
      ⟨evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩), by vd, by vd,
        by vd⟩⟩
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
      fin_cases l <;> simp
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | vd

private lemma vertexData {n : ℕ} (hn : 5 ≤ n) : ∀ v ∈ vertices n, VertexData n v := by
  rcases Nat.even_or_odd n with he | ho
  · exact vertexData_of_even hn he
  · exact vertexData_of_odd hn ho


/-! ### Cones generated by facet normals -/

/-- The cone of nonnegative combinations of the normals with indices in `J`. -/
private def coneOf (n : ℕ) (J : Finset (Fin 5)) : Set (ℝ × ℝ × ℝ) :=
  {θ | ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i ∉ J, c i = 0) ∧ θ = ∑ i, c i • normals n i}

/-- `coneOf n J` as a convex cone. -/
private def coneOfCone (n : ℕ) (J : Finset (Fin 5)) : ConvexCone ℝ (ℝ × ℝ × ℝ) where
  carrier := coneOf n J
  smul_mem' := by
    rintro r hr _ ⟨c, hc0, hcJ, rfl⟩
    refine ⟨fun i => r * c i, fun i => mul_nonneg hr.le (hc0 i),
      fun i hi => by simp [hcJ i hi], ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  add_mem' := by
    rintro _ ⟨c, hc0, hcJ, rfl⟩ _ ⟨d, hd0, hdJ, rfl⟩
    refine ⟨fun i => c i + d i, fun i => add_nonneg (hc0 i) (hd0 i),
      fun i hi => by simp [hcJ i hi, hdJ i hi], ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul]

private lemma zero_mem_coneOf (n : ℕ) (J : Finset (Fin 5)) : (0 : ℝ × ℝ × ℝ) ∈ coneOf n J :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp⟩

private lemma normals_mem_coneOf (n : ℕ) {J : Finset (Fin 5)} {l : Fin 5} (hl : l ∈ J) :
    normals n l ∈ coneOf n J := by
  classical
  refine ⟨fun i => if i = l then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num,
    fun i hi => by dsimp only; split_ifs with h; exacts [absurd (h ▸ hl) hi, rfl], ?_⟩
  simp [ite_smul]

private lemma generatedCone_image_normals (n : ℕ) (J : Finset (Fin 5)) :
    generatedCone (normals n '' (J : Set (Fin 5))) = coneOf n J := by
  classical
  apply Set.Subset.antisymm
  · have : ConvexCone.hull ℝ (insert 0 (normals n '' (J : Set (Fin 5)))) ≤ coneOfCone n J := by
      apply ConvexCone.hull_min
      rintro _ (rfl | ⟨l, hl, rfl⟩)
      · exact zero_mem_coneOf n J
      · exact normals_mem_coneOf n hl
    exact this
  · rintro _ ⟨c, hc0, hcJ, rfl⟩
    have key : ∀ s : Finset (Fin 5), ∑ i ∈ s, c i • normals n i ∈
        ConvexCone.hull ℝ (insert 0 (normals n '' (J : Set (Fin 5)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ConvexCone.subset_hull (by simp)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine ConvexCone.add_mem _ ?_ ih
        rcases (hc0 a).lt_or_eq with h | h
        · have haJ : a ∈ J := by
            by_contra hJ; exact absurd (hcJ a hJ) h.ne'
          exact ConvexCone.smul_mem _ h (ConvexCone.subset_hull (Or.inr ⟨a, haJ, rfl⟩))
        · rw [← h, zero_smul]; exact ConvexCone.subset_hull (by simp)
    exact key Finset.univ

private lemma dot_sum_smul_normals (n : ℕ) (c : Fin 5 → ℝ) (x : ℝ × ℝ × ℝ) :
    dot (∑ i, c i • normals n i) x = ∑ i, c i * dot (normals n i) x := by
  rw [dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_smul_left]

/-! ### Incident facets and normal cones of faces -/

open Classical in
/-- The indices of the facets containing a set. -/
private def incident (n : ℕ) (F : Set (ℝ × ℝ × ℝ)) : Finset (Fin 5) :=
  (facetIndices n).filter (fun i => F ⊆ facet n i)

private lemma mem_incident {n : ℕ} {F : Set (ℝ × ℝ × ℝ)} {i : Fin 5} :
    i ∈ incident n F ↔ i ∈ facetIndices n ∧ F ⊆ facet n i := by
  classical
  simp [incident]

private lemma incidentNormals_eq (n : ℕ) (F : Set (ℝ × ℝ × ℝ)) :
    incidentNormals n F = normals n '' (incident n F : Set (Fin 5)) := by
  ext v
  simp only [incidentNormals, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_incident]
  constructor
  · rintro ⟨i, hi, hF, rfl⟩; exact ⟨i, ⟨hi, hF⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hF⟩, rfl⟩; exact ⟨i, hi, hF, rfl⟩

private lemma coneOf_subset_faceNormalCone {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)} :
    coneOf n (incident n F) ⊆ faceNormalCone n F := by
  rintro _ ⟨c, hc0, hcJ, rfl⟩ x hx y hy
  rw [dot_sum_smul_normals, dot_sum_smul_normals]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ incident n F
  · obtain ⟨hiI, hF⟩ := mem_incident.mp hi
    have hxi : dot (normals n i) x = bounds n i := (hF hx).2
    have hyi := (mem_rnaPolytope_iff hn y).mp hy i hiI
    rw [hxi]
    exact mul_le_mul_of_nonneg_left hyi (hc0 i)
  · simp [hcJ i hi]

private lemma exists_vertex_mem {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)} (hF : F ∈ faces n) :
    ∃ v ∈ vertices n, v ∈ F := by
  obtain ⟨θ, rfl⟩ := (mem_faces_iff hn F).mp hF
  obtain ⟨v, hv, hmin⟩ := exists_min_vertex hn θ
  exact ⟨v, hv, vertices_subset hn hv, hmin⟩

private lemma faces_subset {n : ℕ} {F : Set (ℝ × ℝ × ℝ)} (hF : F ∈ faces n) :
    F ⊆ rnaPolytope n := by
  obtain ⟨hne, hexp⟩ := hF
  obtain ⟨l, rfl⟩ := hexp hne
  exact fun x hx => hx.1

/-- If `θ` is a nonnegative combination of the three facet normals at a vertex `v` of a face
`F`, and `θ` is minimal on all of `F`, then every normal with a positive coefficient belongs to
a facet containing `F`. -/
private lemma pos_coeff_incident {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)} (hF : F ∈ faces n)
    {v : ℝ × ℝ × ℝ} (hvF : v ∈ F) {i j k : Fin 5} (hi : i ∈ facetIndices n)
    (hj : j ∈ facetIndices n) (hk : k ∈ facetIndices n) (hvi : Tight n i v) (hvj : Tight n j v)
    (hvk : Tight n k v) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hθ : a • normals n i + b • normals n j + c • normals n k ∈ faceNormalCone n F) :
    (0 < a → F ⊆ facet n i) ∧ (0 < b → F ⊆ facet n j) ∧ (0 < c → F ⊆ facet n k) := by
  have hFP := faces_subset hF
  have key : ∀ x ∈ F, a * (dot (normals n i) x - bounds n i) +
      b * (dot (normals n j) x - bounds n j) + c * (dot (normals n k) x - bounds n k) = 0 := by
    intro x hx
    have h1 := hθ x hx v (hFP hvF)
    have h2 := hθ v hvF x (hFP hx)
    simp only [dot_add_left, dot_smul_left] at h1 h2
    unfold Tight at hvi hvj hvk
    rw [hvi, hvj, hvk] at h1 h2
    linarith
  have nonneg : ∀ x ∈ F, ∀ l ∈ facetIndices n, 0 ≤ dot (normals n l) x - bounds n l :=
    fun x hx l hl => sub_nonneg.mpr ((mem_rnaPolytope_iff hn x).mp (hFP hx) l hl)
  refine ⟨fun hpos x hx => ⟨hFP hx, ?_⟩, fun hpos x hx => ⟨hFP hx, ?_⟩,
    fun hpos x hx => ⟨hFP hx, ?_⟩⟩
  · have := key x hx
    have e1 := mul_nonneg ha (nonneg x hx i hi)
    have e2 := mul_nonneg hb (nonneg x hx j hj)
    have e3 := mul_nonneg hc (nonneg x hx k hk)
    have : a * (dot (normals n i) x - bounds n i) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hpos.ne'
    linarith
  · have := key x hx
    have e1 := mul_nonneg ha (nonneg x hx i hi)
    have e2 := mul_nonneg hb (nonneg x hx j hj)
    have e3 := mul_nonneg hc (nonneg x hx k hk)
    have : b * (dot (normals n j) x - bounds n j) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hpos.ne'
    linarith
  · have := key x hx
    have e1 := mul_nonneg ha (nonneg x hx i hi)
    have e2 := mul_nonneg hb (nonneg x hx j hj)
    have e3 := mul_nonneg hc (nonneg x hx k hk)
    have : c * (dot (normals n k) x - bounds n k) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hpos.ne'
    linarith

/-- Three-term combinations as combinations over all normals. -/
private lemma sum_three_eq {n : ℕ} (i j k : Fin 5) (a b c : ℝ) :
    ∑ l, ((if l = i then a else 0) + (if l = j then b else 0) + (if l = k then c else 0)) •
      normals n l = a • normals n i + b • normals n j + c • normals n k := by
  simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma faceNormalCone_subset_coneOf {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)}
    (hF : F ∈ faces n) : faceNormalCone n F ⊆ coneOf n (incident n F) := by
  classical
  intro θ hθ
  obtain ⟨v, hv, hvF⟩ := exists_vertex_mem hn hF
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk, hvi, hvj, hvk, hnc, -, -, -, -, -⟩ :=
    vertexData hn v hv
  have hθv : θ ∈ normalCone (rnaPolytope n) v := fun y hy => hθ v hvF y hy
  rw [hnc] at hθv
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hθv
  obtain ⟨hai, hbj, hck⟩ := pos_coeff_incident hn hF hvF hi hj hk hvi hvj hvk ha hb hc hθ
  refine ⟨fun l => (if l = i then a else 0) + (if l = j then b else 0) +
    (if l = k then c else 0), fun l => ?_, fun l hl => ?_, (sum_three_eq i j k a b c).symm⟩
  · dsimp only
    have : (0 : ℝ) ≤ (if l = i then a else 0) := by split_ifs <;> simp [ha]
    have : (0 : ℝ) ≤ (if l = j then b else 0) := by split_ifs <;> simp [hb]
    have : (0 : ℝ) ≤ (if l = k then c else 0) := by split_ifs <;> simp [hc]
    linarith
  · dsimp only
    have zi : (if l = i then a else 0) = 0 := by
      split_ifs with h
      · subst h
        rcases ha.lt_or_eq with h' | h'
        · exact absurd (mem_incident.mpr ⟨hi, hai h'⟩) hl
        · exact h'.symm
      · rfl
    have zj : (if l = j then b else 0) = 0 := by
      split_ifs with h
      · subst h
        rcases hb.lt_or_eq with h' | h'
        · exact absurd (mem_incident.mpr ⟨hj, hbj h'⟩) hl
        · exact h'.symm
      · rfl
    have zk : (if l = k then c else 0) = 0 := by
      split_ifs with h
      · subst h
        rcases hc.lt_or_eq with h' | h'
        · exact absurd (mem_incident.mpr ⟨hk, hck h'⟩) hl
        · exact h'.symm
      · rfl
    rw [zi, zj, zk]; ring

private theorem faceNormalCone_eq {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)} (hF : F ∈ faces n) :
    faceNormalCone n F = generatedCone (incidentNormals n F) := by
  rw [incidentNormals_eq, generatedCone_image_normals]
  exact Set.Subset.antisymm (faceNormalCone_subset_coneOf hn hF)
    (coneOf_subset_faceNormalCone hn)


/-! ### Linear algebra in three dimensions -/

/-- The cross product. -/
private def cross (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

private lemma det3_eq_dot_cross (u v w : ℝ × ℝ × ℝ) : det3 u v w = dot (cross u v) w := by
  simp only [det3, dot, cross]; ring

private lemma det3_swap12 (u v w : ℝ × ℝ × ℝ) : det3 v u w = -det3 u v w := by
  simp only [det3]; ring

private lemma det3_swap23 (u v w : ℝ × ℝ × ℝ) : det3 u w v = -det3 u v w := by
  simp only [det3]; ring

private lemma det3_swap13 (u v w : ℝ × ℝ × ℝ) : det3 w v u = -det3 u v w := by
  simp only [det3]; ring

private lemma cross_ne_zero_of_det3 {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) : cross u v ≠ 0 := by
  intro hc; rw [det3_eq_dot_cross, hc, dot_zero_left] at h; exact h rfl

private lemma exists_eq_smul_cross {u w d : ℝ × ℝ × ℝ} (hu : dot u d = 0) (hw : dot w d = 0)
    (hc : cross u w ≠ 0) : ∃ t : ℝ, d = t • cross u w := by
  set c := cross u w with hcdef
  have e1 : d.2.1 * c.2.2 - d.2.2 * c.2.1 = 0 := by
    simp only [hcdef, cross]; simp only [dot] at hu hw
    linear_combination u.1 * hw - w.1 * hu
  have e2 : d.2.2 * c.1 - d.1 * c.2.2 = 0 := by
    simp only [hcdef, cross]; simp only [dot] at hu hw
    linear_combination u.2.1 * hw - w.2.1 * hu
  have e3 : d.1 * c.2.1 - d.2.1 * c.1 = 0 := by
    simp only [hcdef, cross]; simp only [dot] at hu hw
    linear_combination u.2.2 * hw - w.2.2 * hu
  have hne : c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  rcases hne with h | h | h
  · refine ⟨d.1 / c.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith
  · refine ⟨d.2.1 / c.2.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith
  · refine ⟨d.2.2 / c.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> linarith

private lemma indep3_of_det' {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) : Indep3 u v w :=
  indep3_of_det h

private lemma linearIndependent_three {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) :
    LinearIndependent ℝ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hg
  obtain ⟨h0, h1, h2⟩ := indep3_of_det h (g 0) (g 1) (g 2) hg
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_two {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨h0, h1, -⟩ := indep3_of_det h a b 0 (by rw [hab, zero_smul, add_zero])
  exact ⟨h0, h1⟩

private lemma finrank_prod3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
  simp [Module.finrank_prod]

private lemma le_finrank_of_linearIndependent {m : ℕ} {W : Submodule ℝ (ℝ × ℝ × ℝ)}
    {f : Fin m → ℝ × ℝ × ℝ} (hf : LinearIndependent ℝ f) (hW : ∀ i, f i ∈ W) :
    m ≤ Module.finrank ℝ W := by
  have h1 : Submodule.span ℝ (Set.range f) ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact hW i)
  have h2 := Submodule.finrank_mono h1
  rw [finrank_span_eq_card hf, Fintype.card_fin] at h2
  exact h2

private lemma two_le_finrank_vectorSpan {S : Set (ℝ × ℝ × ℝ)} {p q s z : ℝ × ℝ × ℝ} (hp : p ∈ S)
    (hq : q ∈ S) (hs : s ∈ S) (h : det3 (q - p) (s - p) z ≠ 0) :
    2 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
  refine le_finrank_of_linearIndependent (linearIndependent_two h) fun i => ?_
  fin_cases i
  · exact vsub_mem_vectorSpan ℝ hq hp
  · exact vsub_mem_vectorSpan ℝ hs hp

private lemma three_le_finrank_vectorSpan {S : Set (ℝ × ℝ × ℝ)} {p q s r : ℝ × ℝ × ℝ} (hp : p ∈ S)
    (hq : q ∈ S) (hs : s ∈ S) (hr : r ∈ S) (h : det3 (q - p) (s - p) (r - p) ≠ 0) :
    3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
  refine le_finrank_of_linearIndependent (linearIndependent_three h) fun i => ?_
  fin_cases i
  · exact vsub_mem_vectorSpan ℝ hq hp
  · exact vsub_mem_vectorSpan ℝ hs hp
  · exact vsub_mem_vectorSpan ℝ hr hp

private lemma finrank_vectorSpan_le_one {S : Set (ℝ × ℝ × ℝ)} {u w : ℝ × ℝ × ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, dot u x = a ∧ dot w x = b) (hc : cross u w ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ S) ≤ 1 := by
  have hle : vectorSpan ℝ S ≤ Submodule.span ℝ {cross u w} := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_smul_cross (u := u) (w := w) (d := x -ᵥ y)
      (by rw [vsub_eq_sub, dot_sub_right, (hS x hx).1, (hS y hy).1, sub_self])
      (by rw [vsub_eq_sub, dot_sub_right, (hS x hx).2, (hS y hy).2, sub_self]) hc
    change x -ᵥ y ∈ Submodule.span ℝ {cross u w}
    rw [ht]
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hc).le

private lemma dotLinear_surjective {u : ℝ × ℝ × ℝ} (hu : u ≠ 0) : Function.Surjective
    (dotLinear u) := by
  have hpos : 0 < dot u u := by
    simp only [dot]
    by_contra h
    push Not at h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    have h2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    have h3 : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    exact hu (Prod.ext h1 (Prod.ext h2 h3))
  intro t
  refine ⟨(t / dot u u) • u, ?_⟩
  change dot u ((t / dot u u) • u) = t
  rw [dot_smul_right]; field_simp

private lemma finrank_vectorSpan_le_two {S : Set (ℝ × ℝ × ℝ)} {u : ℝ × ℝ × ℝ} {a : ℝ}
    (hS : ∀ x ∈ S, dot u x = a) (hu : u ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := by
  have hle : vectorSpan ℝ S ≤ LinearMap.ker (dotLinear u) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change dot u (x -ᵥ y) = 0
    rw [vsub_eq_sub, dot_sub_right, hS x hx, hS y hy, sub_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLinear u)
  rw [LinearMap.range_eq_top.mpr (dotLinear_surjective hu), finrank_top, Module.finrank_self,
    finrank_prod3] at hrn
  have := Submodule.finrank_mono hle
  omega


local macro "vdet" : tactic => `(tactic| (
  simp only [det3, normals, oddVertices, evenVertices, Prod.fst_sub, Prod.snd_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; intro h; nlinarith))

private lemma facet_data {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n) :
    ∃ p ∈ vertices n, ∃ q ∈ vertices n, ∃ s ∈ vertices n, Tight n i p ∧ Tight n i q ∧
      Tight n i s ∧ det3 (q - p) (s - p) (normals n i) ≠ 0 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.even_or_odd n with he | ho
  · obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> simp
    · exact ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩),
      evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩),
        evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
    · exact ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩),
      evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩),
        evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
    · exact ⟨evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩),
      evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩),
        evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
    · exact ⟨evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩),
      evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩),
        evenVertices n 5, (by unfold vertices; rw [ite_eq_left he]; exact ⟨5, rfl⟩),
        by vd, by vd, by vd, (by
          simp only [det3, normals, evenVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val]
          intro h
          have hpos : (0 : ℝ) < ((n : ℝ) - 1) * (((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 1) ^ 2 + 1) :=
            mul_pos (by linarith) (by positivity)
          nlinarith [hpos])⟩
    · exact ⟨evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩),
      evenVertices n 1, (by unfold vertices; rw [ite_eq_left he]; exact ⟨1, rfl⟩),
        evenVertices n 2, (by unfold vertices; rw [ite_eq_left he]; exact ⟨2, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> simp
    · exact ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩),
      oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩),
        oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩),
        by vd, by vd, by vd, (by
          simp only [det3, normals, oddVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          intro h
          have hpos : (0 : ℝ) < ((n : ℝ) - 1) * (((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 1) ^ 2 + 1) :=
            mul_pos (by linarith) (by positivity)
          nlinarith [hpos])⟩
    · exact ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩),
      oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩),
        oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
    · exact ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩),
      oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩),
        oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩),
        by vd, by vd, by vd, by vdet⟩
    · exact ⟨oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩),
      oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩),
        oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩),
        by vd, by vd, by vd, (by
          simp only [det3, normals, oddVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
            Matrix.tail_cons]
          intro h
          have hpos : (0 : ℝ) < ((n : ℝ) - 1) * (((n : ℝ) - 2) ^ 2 + ((n : ℝ) - 1) ^ 2 + 1) :=
            mul_pos (by linarith) (by positivity)
          nlinarith [hpos])⟩
    · simp [facetIndices, hne] at hi

private lemma full_dim_data {n : ℕ} (hn : 5 ≤ n) :
    ∃ p ∈ vertices n, ∃ q ∈ vertices n, ∃ s ∈ vertices n, ∃ r ∈ vertices n,
      det3 (q - p) (s - p) (r - p) ≠ 0 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨evenVertices n 3, (by unfold vertices; rw [ite_eq_left he]; exact ⟨3, rfl⟩),
      evenVertices n 4, (by unfold vertices; rw [ite_eq_left he]; exact ⟨4, rfl⟩),
      evenVertices n 5, (by unfold vertices; rw [ite_eq_left he]; exact ⟨5, rfl⟩),
      evenVertices n 0, (by unfold vertices; rw [ite_eq_left he]; exact ⟨0, rfl⟩),
        (by
          simp only [det3, evenVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
            Matrix.cons_val]
          intro h
          have hpos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 4) :=
            mul_pos (pow_pos (by linarith) 2) (by linarith)
          nlinarith [hpos])⟩
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    exact ⟨oddVertices n 0, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨0, rfl⟩),
      oddVertices n 1, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨1, rfl⟩),
      oddVertices n 2, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨2, rfl⟩),
      oddVertices n 3, (by unfold vertices; rw [ite_eq_right hne]; exact ⟨3, rfl⟩),
        (by
          simp only [det3, oddVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
            Matrix.tail_cons]
          intro h
          have hpos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 3) :=
            mul_pos (pow_pos (by linarith) 2) (by linarith)
          nlinarith [hpos])⟩

private lemma normals_ne_zero (n : ℕ) (i : Fin 5) : normals n i ≠ 0 := by
  fin_cases i <;> simp [normals, Prod.ext_iff]


/-! ### Facets -/

private lemma argminSet_zero (n : ℕ) : argminSet n 0 = rnaPolytope n := by
  ext x; simp [argminSet, dot_zero_left]

private lemma argminSet_smul (n : ℕ) {c : ℝ} (hc : 0 < c) (θ : ℝ × ℝ × ℝ) :
    argminSet n (c • θ) = argminSet n θ := by
  ext x
  simp only [argminSet, Set.mem_ofPred_eq, dot_smul_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun y hy => le_of_mul_le_mul_left (h y hy) hc⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun y hy => mul_le_mul_of_nonneg_left (h y hy) hc.le⟩

private lemma facet_eq_argminSet {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n) :
    facet n i = argminSet n (normals n i) := by
  obtain ⟨p, hp, -, -, -, -, hpi, -, -, -⟩ := facet_data hn hi
  ext x
  simp only [facet, argminSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hxi⟩
    exact ⟨hx, fun y hy => hxi ▸ (mem_rnaPolytope_iff hn y).mp hy i hi⟩
  · rintro ⟨hx, h⟩
    have h1 := h p (vertices_subset hn hp)
    have h2 := (mem_rnaPolytope_iff hn x).mp hx i hi
    unfold Tight at hpi
    exact ⟨hx, le_antisymm (hpi ▸ h1) h2⟩

private lemma facet_mem_faces {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n) :
    facet n i ∈ faces n :=
  (mem_faces_iff hn _).mpr ⟨_, facet_eq_argminSet hn hi⟩

private lemma finrank_facet {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n) :
    Module.finrank ℝ (affineSpan ℝ (facet n i)).direction = 2 := by
  rw [direction_affineSpan]
  obtain ⟨p, hp, q, hq, s, hs, hpi, hqi, hsi, hdet⟩ := facet_data hn hi
  refine le_antisymm (finrank_vectorSpan_le_two (u := normals n i) (a := bounds n i)
    (fun x hx => hx.2) (normals_ne_zero n i)) ?_
  exact two_le_finrank_vectorSpan ⟨vertices_subset hn hp, hpi⟩ ⟨vertices_subset hn hq, hqi⟩
    ⟨vertices_subset hn hs, hsi⟩ hdet

private lemma finrank_rnaPolytope {n : ℕ} (hn : 5 ≤ n) :
    Module.finrank ℝ (affineSpan ℝ (rnaPolytope n)).direction = 3 := by
  rw [direction_affineSpan]
  obtain ⟨p, hp, q, hq, s, hs, r, hr, hdet⟩ := full_dim_data hn
  refine le_antisymm ?_ (three_le_finrank_vectorSpan (vertices_subset hn hp)
    (vertices_subset hn hq) (vertices_subset hn hs) (vertices_subset hn hr) hdet)
  exact (Submodule.finrank_le _).trans finrank_prod3.le

private lemma incident_subset_triple {n : ℕ} {F : Set (ℝ × ℝ × ℝ)} {v : ℝ × ℝ × ℝ} (hvF : v ∈ F)
    {i j k : Fin 5}
    (hstrict : ∀ l ∈ facetIndices n, l ≠ i → l ≠ j → l ≠ k → Strict n l v) :
    ∀ l ∈ incident n F, l = i ∨ l = j ∨ l = k := by
  intro l hl
  obtain ⟨hlI, hF⟩ := mem_incident.mp hl
  by_contra h
  push Not at h
  have hs := hstrict l hlI h.1 h.2.1 h.2.2
  have ht := (hF hvF).2
  unfold Strict at hs
  linarith

private lemma det3_cyclic (u v w : ℝ × ℝ × ℝ) : det3 v w u = det3 u v w := by
  simp only [det3]; ring

/-- Any two distinct normals of an independent triple, with the third one, have a nonzero
determinant. -/
private lemma det3_pair_ne_zero {n : ℕ} {i j k l m : Fin 5}
    (hdet : det3 (normals n i) (normals n j) (normals n k) ≠ 0)
    (hl : l = i ∨ l = j ∨ l = k) (hm : m = i ∨ m = j ∨ m = k) (hlm : l ≠ m) :
    ∃ r, det3 (normals n l) (normals n m) (normals n r) ≠ 0 := by
  rcases hl with hl | hl | hl <;> rcases hm with hm | hm | hm <;> rw [hl, hm] at hlm ⊢ <;>
  first
  | exact absurd rfl hlm
  | exact ⟨k, hdet⟩
  | exact ⟨j, by rw [det3_swap23]; exact neg_ne_zero.mpr hdet⟩
  | exact ⟨k, by rw [det3_swap12]; exact neg_ne_zero.mpr hdet⟩
  | exact ⟨i, by rw [det3_cyclic]; exact hdet⟩
  | exact ⟨j, by rw [← det3_cyclic]; exact hdet⟩
  | exact ⟨i, by rw [det3_swap13]; exact neg_ne_zero.mpr hdet⟩

private lemma two_incident_finrank_le {n : ℕ} {F : Set (ℝ × ℝ × ℝ)} {l m r : Fin 5}
    (hl : F ⊆ facet n l) (hm : F ⊆ facet n m)
    (hdet : det3 (normals n l) (normals n m) (normals n r) ≠ 0) :
    Module.finrank ℝ (affineSpan ℝ F).direction ≤ 1 := by
  rw [direction_affineSpan]
  exact finrank_vectorSpan_le_one (u := normals n l) (w := normals n m) (a := bounds n l)
    (b := bounds n m) (fun x hx => ⟨(hl hx).2, (hm hx).2⟩) (cross_ne_zero_of_det3 hdet)

private theorem facets_eq {n : ℕ} (hn : 5 ≤ n) :
    facets n = facet n '' (facetIndices n : Set (Fin 5)) := by
  classical
  ext F
  constructor
  · rintro ⟨hF, hdim⟩
    obtain ⟨θ, hθF⟩ := (mem_faces_iff hn F).mp hF
    have hθ : θ ∈ faceNormalCone n F := by
      intro x hx y hy; rw [hθF] at hx; exact hx.2 y hy
    obtain ⟨c, hc0, hcJ, hθc⟩ := faceNormalCone_subset_coneOf hn hF hθ
    obtain ⟨v, hv, hvF⟩ := exists_vertex_mem hn hF
    obtain ⟨i, j, k, -, -, -, hij, hik, hjk, -, -, -, -, hstrict, hdet, -, -, -⟩ :=
      vertexData hn v hv
    have hsub := incident_subset_triple hvF hstrict
    by_cases h2 : ∃ l ∈ incident n F, ∃ m ∈ incident n F, l ≠ m
    · obtain ⟨l, hl, m, hm, hlm⟩ := h2
      obtain ⟨r, hr⟩ := det3_pair_ne_zero hdet (hsub l hl) (hsub m hm) hlm
      have := two_incident_finrank_le (mem_incident.mp hl).2 (mem_incident.mp hm).2 hr
      omega
    · push Not at h2
      by_cases hne : (incident n F).Nonempty
      · obtain ⟨l, hl⟩ := hne
        have hθl : θ = c l • normals n l := by
          rw [hθc, Finset.sum_eq_single l]
          · intro x _ hx
            have : x ∉ incident n F := fun hxI => hx (h2 x hxI l hl)
            simp [hcJ x this]
          · simp
        rcases (hc0 l).lt_or_eq with hpos | hzero
        · refine ⟨l, (mem_incident.mp hl).1, ?_⟩
          rw [hθF, hθl, argminSet_smul n hpos, facet_eq_argminSet hn (mem_incident.mp hl).1]
        · rw [hθl, ← hzero, zero_smul, argminSet_zero] at hθF
          rw [hθF, finrank_rnaPolytope hn] at hdim
          omega
      · have hθ0 : θ = 0 := by
          rw [hθc]
          refine Finset.sum_eq_zero fun x _ => ?_
          have : x ∉ incident n F := fun hxI => hne ⟨x, hxI⟩
          simp [hcJ x this]
        rw [hθ0, argminSet_zero] at hθF
        rw [hθF, finrank_rnaPolytope hn] at hdim
        omega
  · rintro ⟨i, hi, rfl⟩
    exact ⟨facet_mem_faces hn hi, finrank_facet hn hi⟩


/-! ### Rays of the normal fan -/

private lemma span_coneOf (n : ℕ) (J : Finset (Fin 5)) :
    Submodule.span ℝ (coneOf n J) = Submodule.span ℝ (normals n '' (J : Set (Fin 5))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, -, hcJ, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hcJ i hi, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_mono ?_
    rintro _ ⟨l, hl, rfl⟩
    exact normals_mem_coneOf n hl

private lemma incident_facet {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n) :
    incident n (facet n i) = {i} := by
  ext l
  simp only [Finset.mem_singleton]
  constructor
  · intro hl
    by_contra hli
    obtain ⟨p, hp, -, -, -, -, hpi, -, -, -⟩ := facet_data hn hi
    have hpF : p ∈ facet n i := ⟨vertices_subset hn hp, hpi⟩
    obtain ⟨a, b, c, -, -, -, hab, hac, hbc, -, -, -, -, hstrict, hdet, -, -, -⟩ :=
      vertexData hn p hp
    have hsub := incident_subset_triple hpF hstrict
    obtain ⟨r, hr⟩ := det3_pair_ne_zero hdet (hsub l hl)
      (hsub i (mem_incident.mpr ⟨hi, subset_rfl⟩)) hli
    have h1 := two_incident_finrank_le (mem_incident.mp hl).2 (subset_refl _) hr
    rw [finrank_facet hn hi] at h1
    omega
  · rintro rfl; exact mem_incident.mpr ⟨hi, subset_rfl⟩

private lemma faceNormalCone_eq_coneOf {n : ℕ} (hn : 5 ≤ n) {F : Set (ℝ × ℝ × ℝ)}
    (hF : F ∈ faces n) :
    faceNormalCone n F = coneOf n (incident n F) := by
  rw [faceNormalCone_eq hn hF, incidentNormals_eq, generatedCone_image_normals]

private theorem fanRays_eq {n : ℕ} (hn : 5 ≤ n) :
    fanRays n = {C | ∃ i ∈ facetIndices n, C = generatedCone {normals n i}} := by
  classical
  ext C
  constructor
  · rintro ⟨⟨F, hF, rfl⟩, hdim⟩
    rw [faceNormalCone_eq_coneOf hn hF, span_coneOf] at hdim
    obtain ⟨v, hv, hvF⟩ := exists_vertex_mem hn hF
    obtain ⟨i, j, k, -, -, -, hij, hik, hjk, -, -, -, -, hstrict, hdet, -, -, -⟩ :=
      vertexData hn v hv
    have hsub := incident_subset_triple hvF hstrict
    by_cases h2 : ∃ l ∈ incident n F, ∃ m ∈ incident n F, l ≠ m
    · obtain ⟨l, hl, m, hm, hlm⟩ := h2
      obtain ⟨r, hr⟩ := det3_pair_ne_zero hdet (hsub l hl) (hsub m hm) hlm
      have := le_finrank_of_linearIndependent (linearIndependent_two hr)
        (W := Submodule.span ℝ (normals n '' (incident n F : Set (Fin 5)))) (fun x => by
          fin_cases x
          · exact Submodule.subset_span ⟨l, hl, rfl⟩
          · exact Submodule.subset_span ⟨m, hm, rfl⟩)
      omega
    · push Not at h2
      by_cases hne : (incident n F).Nonempty
      · obtain ⟨l, hl⟩ := hne
        have hI : incident n F = {l} := by
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => h2 x hx l hl, fun hx => hx ▸ hl⟩
        refine ⟨l, (mem_incident.mp hl).1, ?_⟩
        rw [faceNormalCone_eq_coneOf hn hF, hI, ← generatedCone_image_normals,
          Finset.coe_singleton, Set.image_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, Set.image_empty,
          Submodule.span_empty, finrank_bot] at hdim
        exact absurd hdim (by norm_num)
  · rintro ⟨i, hi, rfl⟩
    have hC : generatedCone {normals n i} = faceNormalCone n (facet n i) := by
      rw [faceNormalCone_eq_coneOf hn (facet_mem_faces hn hi), incident_facet hn hi,
        ← generatedCone_image_normals, Finset.coe_singleton, Set.image_singleton]
    refine ⟨⟨facet n i, facet_mem_faces hn hi, hC.symm⟩, ?_⟩
    rw [hC, faceNormalCone_eq_coneOf hn (facet_mem_faces hn hi), incident_facet hn hi,
      span_coneOf, Finset.coe_singleton, Set.image_singleton]
    exact finrank_span_singleton (normals_ne_zero n i)


/-! ### Intrinsic interiors -/

section RelInt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intrinsicInterior_eq_interior_of_top {s : Set E} (h : affineSpan ℝ s = ⊤) :
    intrinsicInterior ℝ s = interior s := by
  have hU : ((affineSpan ℝ s : AffineSubspace ℝ E) : Set E) = Set.univ := by rw [h]; rfl
  let e : affineSpan ℝ s ≃ₜ E := (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ E)
  have he : ((↑) : affineSpan ℝ s → E) = e := rfl
  rw [intrinsicInterior, he, e.image_interior, e.image_preimage]

private lemma intrinsicFrontier_eq_frontier_of_top {s : Set E} (h : affineSpan ℝ s = ⊤) :
    intrinsicFrontier ℝ s = frontier s := by
  have hU : ((affineSpan ℝ s : AffineSubspace ℝ E) : Set E) = Set.univ := by rw [h]; rfl
  let e : affineSpan ℝ s ≃ₜ E := (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ E)
  have he : ((↑) : affineSpan ℝ s → E) = e := rfl
  rw [intrinsicFrontier, he, e.image_frontier, e.image_preimage]

end RelInt

private lemma intrinsicInterior_Ici : intrinsicInterior ℝ (Set.Ici (0 : ℝ)) = Set.Ioi 0 := by
  have h : affineSpan ℝ (Set.Ici (0 : ℝ)) = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    rw [(convex_Ici (0 : ℝ)).convexHull_eq, interior_Ici]
    exact ⟨1, by norm_num⟩
  rw [intrinsicInterior_eq_interior_of_top h, interior_Ici]

/-- The coordinate set `[0, ∞)` or `{0}`. -/
private def coordSet (P : Prop) [Decidable P] : Set ℝ := if P then Set.Ici 0 else {0}

/-- Its intrinsic interior, `(0, ∞)` or `{0}`. -/
private def coordSetInt (P : Prop) [Decidable P] : Set ℝ := if P then Set.Ioi 0 else {0}

private lemma intrinsicInterior_coordSet (P : Prop) [Decidable P] :
    intrinsicInterior ℝ (coordSet P) = coordSetInt P := by
  unfold coordSet coordSetInt
  split_ifs
  · exact intrinsicInterior_Ici
  · exact intrinsicInterior_singleton _

/-- The linear map `x ↦ x₁ u + x₂ v + x₃ w`. -/
private def triLin (u v w : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun x := x.1 • u + x.2.1 • v + x.2.2 • w
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]

@[simp] private lemma triLin_apply (u v w x : ℝ × ℝ × ℝ) :
    triLin u v w x = x.1 • u + x.2.1 • v + x.2.2 • w := rfl

private lemma triLin_injective {u v w : ℝ × ℝ × ℝ} (h : Indep3 u v w) :
    Function.Injective (triLin u v w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h _ _ _ hx
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- `triLin` as a continuous affine equivalence. -/
private def triEquiv {u v w : ℝ × ℝ × ℝ} (h : Indep3 u v w) : (ℝ × ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ × ℝ) :=
  (LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofInjectiveEndo (triLin u v w) (triLin_injective h))).toContinuousAffineEquiv

private lemma coe_triEquiv {u v w : ℝ × ℝ × ℝ}
    (h : Indep3 u v w) : ⇑(triEquiv h) = triLin u v w := rfl

private lemma intrinsicInterior_triLin_image {u v w : ℝ × ℝ × ℝ} (h : Indep3 u v w)
    (A B C : Set ℝ) :
    intrinsicInterior ℝ (triLin u v w '' (A ×ˢ (B ×ˢ C))) =
      triLin u v w '' (intrinsicInterior ℝ A ×ˢ
        (intrinsicInterior ℝ B ×ˢ intrinsicInterior ℝ C)) := by
  rw [← coe_triEquiv h, ContinuousAffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq,
    intrinsicInterior_prod_eq]

private lemma mem_triLin_image_iff {u v w : ℝ × ℝ × ℝ} {A B C : Set ℝ} {θ : ℝ × ℝ × ℝ} :
    θ ∈ triLin u v w '' (A ×ˢ (B ×ˢ C)) ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, θ = a • u + b • v + c • w := by
  constructor
  · rintro ⟨x, ⟨ha, hb, hc⟩, rfl⟩; exact ⟨x.1, ha, x.2.1, hb, x.2.2, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩; exact ⟨(a, b, c), ⟨ha, hb, hc⟩, rfl⟩


/-! ### Optimal faces and the relative interiors of their normal cones -/

private lemma mem_faceNormalCone_argminSet (n : ℕ) (θ : ℝ × ℝ × ℝ) :
    θ ∈ faceNormalCone n (argminSet n θ) := fun _ hx y hy => hx.2 y hy

private lemma coneOf_eq_triLin_image {n : ℕ} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    {J : Finset (Fin 5)} (hJ : ∀ l ∈ J, l = i ∨ l = j ∨ l = k) :
    coneOf n J = triLin (normals n i) (normals n j) (normals n k) ''
      (coordSet (i ∈ J) ×ˢ (coordSet (j ∈ J) ×ˢ coordSet (k ∈ J))) := by
  classical
  ext θ
  rw [mem_triLin_image_iff]
  constructor
  · rintro ⟨c, hc0, hcJ, rfl⟩
    have hsum : ∑ l, c l • normals n l =
        c i • normals n i + c j • normals n j + c k • normals n k := by
      rw [← Finset.sum_subset (Finset.subset_univ {i, j, k})]
      · rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton, add_assoc]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have : l ∉ J := fun hlJ => by
          rcases hJ l hlJ with h | h | h
          · exact hl.1 h
          · exact hl.2.1 h
          · exact hl.2.2 h
        rw [hcJ l this, zero_smul]
    have hmem : ∀ l, c l ∈ coordSet (l ∈ J) := fun l => by
      unfold coordSet
      split_ifs with h
      · exact hc0 l
      · exact hcJ l h
    exact ⟨c i, hmem i, c j, hmem j, c k, hmem k, hsum⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    have nn : ∀ (P : Prop) [Decidable P] (x : ℝ), x ∈ coordSet P → 0 ≤ x := fun P _ x hx => by
      unfold coordSet at hx
      split_ifs at hx
      · exact hx
      · rw [Set.mem_singleton_iff.mp hx]
    have zz : ∀ (P : Prop) [Decidable P] (x : ℝ), x ∈ coordSet P → ¬ P → x = 0 :=
      fun P _ x hx hP => by
        unfold coordSet at hx
        rw [ite_eq_right hP] at hx
        exact hx
    refine ⟨fun l => (if l = i then a else 0) + (if l = j then b else 0) +
      (if l = k then c else 0), fun l => ?_, fun l hl => ?_, (sum_three_eq i j k a b c).symm⟩
    · dsimp only
      have h1 : (0 : ℝ) ≤ (if l = i then a else 0) := by
        split_ifs <;> simp [nn _ a ha]
      have h2 : (0 : ℝ) ≤ (if l = j then b else 0) := by
        split_ifs <;> simp [nn _ b hb]
      have h3 : (0 : ℝ) ≤ (if l = k then c else 0) := by
        split_ifs <;> simp [nn _ c hc]
      linarith
    · dsimp only
      have h1 : (if l = i then a else 0) = 0 := by
        split_ifs with h
        · subst h; exact zz _ a ha hl
        · rfl
      have h2 : (if l = j then b else 0) = 0 := by
        split_ifs with h
        · subst h; exact zz _ b hb hl
        · rfl
      have h3 : (if l = k then c else 0) = 0 := by
        split_ifs with h
        · subst h; exact zz _ c hc hl
        · rfl
      rw [h1, h2, h3]; ring

/-- The coefficient of a normal at a vertex of the optimal face is positive exactly when the
normal's facet contains the face. -/
private lemma coeff_mem_coordSetInt {n : ℕ} (hn : 5 ≤ n) {θ v w : ℝ × ℝ × ℝ}
    (hvF : v ∈ argminSet n θ) {i j k : Fin 5} (hi : i ∈ facetIndices n)
    (hj : j ∈ facetIndices n) (hk : k ∈ facetIndices n) (hvi : Tight n i v) (hvj : Tight n j v)
    (hvk : Tight n k v) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hθ : θ = a • normals n i + b • normals n j + c • normals n k) (hw : w ∈ vertices n)
    (hwj : Tight n j w) (hwk : Tight n k w) (hwi : Strict n i w) :
    a ∈ coordSetInt (i ∈ incident n (argminSet n θ)) := by
  classical
  have hF : argminSet n θ ∈ faces n := (mem_faces_iff hn _).mpr ⟨θ, rfl⟩
  unfold coordSetInt
  split_ifs with hI
  · rcases ha.lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hwP := vertices_subset hn hw
      have hwF : w ∈ argminSet n θ := by
        refine ⟨hwP, fun y hy => ?_⟩
        have h1 := hvF.2 y hy
        have : dot θ w = dot θ v := by
          rw [hθ, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
            dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left]
          unfold Tight at hvi hvj hvk hwj hwk
          rw [hvj, hvk, hwj, hwk, ← hzero, zero_mul, zero_mul]
        linarith
      have := ((mem_incident.mp hI).2 hwF).2
      unfold Strict at hwi
      linarith
  · rcases ha.lt_or_eq with hpos | hzero
    · exfalso
      have hθF : a • normals n i + b • normals n j + c • normals n k ∈
          faceNormalCone n (argminSet n θ) := hθ ▸ mem_faceNormalCone_argminSet n θ
      exact hI (mem_incident.mpr ⟨hi,
        (pos_coeff_incident hn hF hvF hi hj hk hvi hvj hvk ha hb hc hθF).1 hpos⟩)
    · exact Set.mem_singleton_iff.mpr hzero.symm

private theorem mem_intrinsicInterior_faceNormalCone_argminSet {n : ℕ} (hn : 5 ≤ n)
    (θ : ℝ × ℝ × ℝ) : θ ∈ intrinsicInterior ℝ (faceNormalCone n (argminSet n θ)) := by
  classical
  have hF : argminSet n θ ∈ faces n := (mem_faces_iff hn _).mpr ⟨θ, rfl⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_vertex hn θ
  have hvF : v ∈ argminSet n θ := ⟨vertices_subset hn hv, hmin⟩
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk, hvi, hvj, hvk, hnc, hstrict, hdet,
    ⟨wi, hwi, hwij, hwik, hwii⟩, ⟨wj, hwj, hwji, hwjk, hwjj⟩, ⟨wk, hwk, hwki, hwkj, hwkk⟩⟩ :=
    vertexData hn v hv
  have hθv : θ ∈ normalCone (rnaPolytope n) v := hmin
  rw [hnc] at hθv
  obtain ⟨a, b, c, ha, hb, hc, hθ⟩ := hθv
  rw [faceNormalCone_eq_coneOf hn hF,
    coneOf_eq_triLin_image hij hik hjk (incident_subset_triple hvF hstrict),
    intrinsicInterior_triLin_image (indep3_of_det hdet), intrinsicInterior_coordSet,
    intrinsicInterior_coordSet, intrinsicInterior_coordSet, mem_triLin_image_iff]
  refine ⟨a, ?_, b, ?_, c, ?_, hθ⟩
  · exact coeff_mem_coordSetInt hn hvF hi hj hk hvi hvj hvk ha hb hc hθ hwi hwij hwik hwii
  · exact coeff_mem_coordSetInt hn hvF hj hi hk hvj hvi hvk hb ha hc
      (by rw [hθ]; abel) hwj hwji hwjk hwjj
  · exact coeff_mem_coordSetInt hn hvF hk hi hj hvk hvi hvj hc ha hb
      (by rw [hθ]; abel) hwk hwki hwkj hwkk


/-! ### Vertices as unique minimizers; extreme points -/

private lemma eq_of_tight3 {n : ℕ} {i j k : Fin 5}
    (hdet : det3 (normals n i) (normals n j) (normals n k) ≠ 0) {v x : ℝ × ℝ × ℝ}
    (hvi : Tight n i v) (hvj : Tight n j v) (hvk : Tight n k v) (hxi : Tight n i x)
    (hxj : Tight n j x) (hxk : Tight n k x) : x = v := by
  unfold Tight at *
  obtain ⟨t, ht⟩ := exists_eq_smul_cross (u := normals n i) (w := normals n j) (d := x - v)
    (by rw [dot_sub_right, hxi, hvi, sub_self]) (by rw [dot_sub_right, hxj, hvj, sub_self])
    (cross_ne_zero_of_det3 hdet)
  have h3 : dot (normals n k) (x - v) = 0 := by rw [dot_sub_right, hxk, hvk, sub_self]
  have hdot : dot (normals n k) (cross (normals n i) (normals n j)) =
      det3 (normals n i) (normals n j) (normals n k) := by
    rw [det3_eq_dot_cross]; simp only [dot]; ring
  rw [ht, dot_smul_right, hdot] at h3
  have ht0 : t = 0 := (mul_eq_zero.mp h3).resolve_right hdet
  rw [ht0, zero_smul] at ht
  exact (sub_eq_zero.mp ht)

private lemma argminSet_vertex {n : ℕ} (hn : 5 ≤ n) {v : ℝ × ℝ × ℝ} (hv : v ∈ vertices n) :
    ∃ θ, argminSet n θ = {v} := by
  obtain ⟨i, j, k, hi, hj, hk, -, -, -, hvi, hvj, hvk, -, -, hdet, -, -, -⟩ := vertexData hn v hv
  refine ⟨normals n i + normals n j + normals n k, ?_⟩
  have hge : ∀ y ∈ rnaPolytope n, ∀ l ∈ facetIndices n, bounds n l ≤ dot (normals n l) y :=
    fun y hy => (mem_rnaPolytope_iff hn y).mp hy
  unfold Tight at hvi hvj hvk
  ext x
  simp only [argminSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, dot_add_left]
  constructor
  · rintro ⟨hx, hmin⟩
    have h := hmin v (vertices_subset hn hv)
    have h1 := hge x hx i hi
    have h2 := hge x hx j hj
    have h3 := hge x hx k hk
    exact eq_of_tight3 hdet hvi hvj hvk (by unfold Tight; linarith) (by unfold Tight; linarith)
      (by unfold Tight; linarith)
  · rintro rfl
    refine ⟨vertices_subset hn hv, fun y hy => ?_⟩
    have h1 := hge y hy i hi
    have h2 := hge y hy j hj
    have h3 := hge y hy k hk
    linarith

private theorem extremePoints_rnaPolytope {n : ℕ} (hn : 5 ≤ n) :
    (rnaPolytope n).extremePoints ℝ = vertices n := by
  apply Set.Subset.antisymm
  · rw [rnaPolytope_eq_hull hn]; exact extremePoints_convexHull_subset
  · intro v hv
    obtain ⟨θ, hθ⟩ := argminSet_vertex hn hv
    have hvA : v ∈ argminSet n θ := hθ ▸ Set.mem_singleton v
    rw [mem_extremePoints]
    refine ⟨vertices_subset hn hv, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hv'⟩ := hseg
    have e := congrArg (dot θ) hv'
    rw [dot_add_right, dot_smul_right, dot_smul_right] at e
    have h1 := hvA.2 x₁ hx₁
    have h2 := hvA.2 x₂ hx₂
    have hlin : a * (dot θ x₁ - dot θ v) + b * (dot θ x₂ - dot θ v) = 0 := by
      linear_combination e - (dot θ v) * hab
    have p1 := mul_nonneg ha.le (sub_nonneg.mpr h1)
    have p2 := mul_nonneg hb.le (sub_nonneg.mpr h2)
    have q1 : a * (dot θ x₁ - dot θ v) = 0 := by linarith
    have q2 : b * (dot θ x₂ - dot θ v) = 0 := by linarith
    have hm1 : dot θ x₁ = dot θ v :=
      sub_eq_zero.mp ((mul_eq_zero.mp q1).resolve_left ha.ne')
    have hm2 : dot θ x₂ = dot θ v :=
      sub_eq_zero.mp ((mul_eq_zero.mp q2).resolve_left hb.ne')
    have hx₁A : x₁ ∈ argminSet n θ := ⟨hx₁, fun y hy => hm1 ▸ hvA.2 y hy⟩
    have hx₂A : x₂ ∈ argminSet n θ := ⟨hx₂, fun y hy => hm2 ▸ hvA.2 y hy⟩
    rw [hθ] at hx₁A hx₂A
    exact ⟨hx₁A, hx₂A⟩

private theorem affineIndependent_oddVertices {n : ℕ} (hn : 5 ≤ n) :
    AffineIndependent ℝ (oddVertices n) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : ℝ × ℝ × ℝ),
    Finset.weightedVSubOfPoint_apply] at hs
  simp only [vsub_eq_sub, sub_zero] at hs
  rw [Fin.sum_univ_four] at hw hs
  have hdet : det3 (oddVertices n 0 - oddVertices n 3) (oddVertices n 1 - oddVertices n 3)
      (oddVertices n 2 - oddVertices n 3) ≠ 0 := by
    simp only [det3, oddVertices, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons]
    intro h
    have hpos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 3) :=
      mul_pos (pow_pos (by linarith) 2) (by linarith)
    nlinarith [hpos]
  have h3 : w 3 = -(w 0 + w 1 + w 2) := by linarith
  have hcomb : w 0 • (oddVertices n 0 - oddVertices n 3) + w 1 • (oddVertices n 1 -
      oddVertices n 3) + w 2 • (oddVertices n 2 - oddVertices n 3) = 0 := by
    rw [← hs, h3]; simp only [smul_sub, neg_smul, add_smul]; abel
  obtain ⟨h0, h1, h2⟩ := indep3_of_det hdet _ _ _ hcomb
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h3, h0, h1, h2]; ring

/-! ### Minimizers on a convex hull -/

private lemma mem_convexHull_filter_of_dot_eq {S : Finset (ℝ × ℝ × ℝ)} {x θ : ℝ × ℝ × ℝ} {m : ℝ}
    (hx : x ∈ convexHull ℝ (S : Set (ℝ × ℝ × ℝ))) (hm : ∀ w ∈ S, m ≤ dot θ w)
    (hxm : dot θ x = m) :
    x ∈ convexHull ℝ ((S.filter (fun w => dot θ w = m) : Finset _) : Set (ℝ × ℝ × ℝ)) := by
  classical
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨wt, hw0, hw1, hwx⟩ := hx
  have hsum : ∑ y ∈ S, wt y * (dot θ y - m) = 0 := by
    have e := congrArg (dot θ) hwx
    rw [dot_sum_right] at e
    simp only [dot_smul_right] at e
    rw [Finset.sum_congr rfl (fun y _ => mul_sub (wt y) (dot θ y) m), Finset.sum_sub_distrib,
      e, ← Finset.sum_mul, hw1, hxm, one_mul, sub_self]
  have hzero : ∀ y ∈ S, wt y * (dot θ y - m) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hm y hy))).mp hsum
  have hw_zero : ∀ y ∈ S, dot θ y ≠ m → wt y = 0 := fun y hy hne =>
    (mul_eq_zero.mp (hzero y hy)).resolve_right (sub_ne_zero.mpr hne)
  refine ⟨wt, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne]
    · exact hw1
    · intro y hy hne; by_contra h; exact hne (hw_zero y hy h)
  · rw [Finset.sum_filter_of_ne]
    · exact hwx
    · intro y hy hne; by_contra h; rw [hw_zero y hy h, zero_smul] at hne; exact hne rfl

/-! ### Optimality -/

private lemma optimal_iff_mem_argminSet {n : ℕ} {θ : ℝ × ℝ × ℝ} {t : PlaneTree} (ht : t ∈ trees n) :
    Optimal n θ t ↔ countVector t ∈ argminSet n θ := by
  have hmem : ∀ u ∈ trees n, countVector u ∈ rnaPolytope n :=
    fun u hu => subset_convexHull ℝ _ ⟨u, hu, rfl⟩
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hmem t ht, fun y hy => ?_⟩
    have hsub : countVector '' {u | numEdges u = n} ⊆
        {y | dot θ (countVector t) ≤ dot θ y} := by
      rintro _ ⟨u, hu, rfl⟩; exact h u hu
    exact convexHull_min hsub (convex_dot_ge θ _) hy
  · rintro ⟨-, h⟩
    exact ⟨ht, fun u hu => h _ (hmem u hu)⟩

private lemma vertex_lattice {n : ℕ} (hn : 5 ≤ n) {v : ℝ × ℝ × ℝ} (hv : v ∈ vertices n) :
    ∃ z : ℤ × ℤ × ℤ, latticePoint z = v := by
  unfold vertices at hv
  split_ifs at hv with he
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · exact ⟨(1, k + 1, 0), by simp [latticePoint, evenVertices]; ring⟩
    · exact ⟨(1, k, 1), by simp [latticePoint, evenVertices]⟩
    · exact ⟨(2, k + 1, 0), by simp [latticePoint, evenVertices]; ring⟩
    · exact ⟨(1, k + k - 1, 0), by simp [latticePoint, evenVertices]⟩
    · exact ⟨(1, 1, k + k - 1), by simp [latticePoint, evenVertices]⟩
    · exact ⟨(k + k, k + k, 0), by simp [latticePoint, evenVertices]⟩
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · exact ⟨(1, k + 1, 0), by simp [latticePoint, oddVertices]; ring⟩
    · exact ⟨(1, 2 * k, 0), by simp [latticePoint, oddVertices]⟩
    · exact ⟨(1, 1, 2 * k), by simp [latticePoint, oddVertices]⟩
    · exact ⟨(2 * k + 1, 2 * k + 1, 0), by simp [latticePoint,
      oddVertices]⟩

private theorem generic_optimal {n : ℕ} (hn : 5 ≤ n) {θ : ℝ × ℝ × ℝ} (hθ : Generic n θ) :
    ∃ v ∈ vertices n, (∀ t ∈ trees n, Optimal n θ t ↔ countVector t = v) ∧
      ∃ t ∈ trees n, countVector t = v := by
  classical
  obtain ⟨v, hv, hmin⟩ := exists_min_vertex hn θ
  have hA : argminSet n θ = {v} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmin⟩
      have hxv : dot θ x = dot θ v :=
        le_antisymm (hxmin v (vertices_subset hn hv)) (hmin x hx)
      rw [rnaPolytope_eq_hull hn, ← coe_vtxs] at hx
      have := mem_convexHull_filter_of_dot_eq hx
        (fun w hw => hmin w (vertices_subset hn (coe_vtxs n ▸ hw))) hxv
      have hfilt : ((vtxs n).filter (fun w => dot θ w = dot θ v) : Set (ℝ × ℝ × ℝ)) ⊆ {v} := by
        intro w hw
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
        by_contra hne
        exact hθ w (coe_vtxs n ▸ hw.1) v hv hne hw.2
      have := convexHull_mono hfilt this
      rwa [convexHull_singleton] at this
    · rintro rfl; exact ⟨vertices_subset hn hv, hmin⟩
  refine ⟨v, hv, fun t ht => ?_, ?_⟩
  · rw [optimal_iff_mem_argminSet ht, hA, Set.mem_singleton_iff]
  · obtain ⟨z, hz⟩ := vertex_lattice hn hv
    obtain ⟨t, ht, htv⟩ := exists_tree_of_lattice hn (z := z) (hz ▸ vertices_subset hn hv)
    exact ⟨t, ht, htv.trans hz⟩


/-! ### Triangles -/

/-- The closed planar triangle `{(b, c) | b, c ≥ 0, b + c ≤ 1}`. -/
private def stdTri : Set (ℝ × ℝ) := {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 1}

/-- The open planar triangle `{(b, c) | b, c > 0, b + c < 1}`. -/
private def stdTriOpen : Set (ℝ × ℝ) := {y | 0 < y.1 ∧ 0 < y.2 ∧ y.1 + y.2 < 1}

private lemma interior_stdTri : interior stdTri = stdTriOpen := by
  have hfst : Function.Surjective (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    fun t => ⟨(t, 0), rfl⟩
  have hsnd : Function.Surjective (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    fun t => ⟨(0, t), rfl⟩
  have hsum : Function.Surjective (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    fun t => ⟨(t, 0), by simp⟩
  have e : stdTri = (ContinuousLinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Ici 0 ∩
      (ContinuousLinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Ici 0 ∩
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Iic 1 := by
    ext y; simp [stdTri, and_assoc]
  rw [e, interior_inter, interior_inter, ContinuousLinearMap.interior_preimage _ hfst,
    ContinuousLinearMap.interior_preimage _ hsnd, ContinuousLinearMap.interior_preimage _ hsum,
    interior_Ici, interior_Iic]
  ext y; simp [stdTriOpen, and_assoc]

private lemma intrinsicInterior_stdTri : intrinsicInterior ℝ stdTri = stdTriOpen := by
  have h : affineSpan ℝ stdTri = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    refine ⟨(1 / 3, 1 / 3), interior_mono (subset_convexHull ℝ _) ?_⟩
    rw [interior_stdTri]
    simp only [stdTriOpen, Set.mem_ofPred_eq]
    norm_num
  rw [intrinsicInterior_eq_interior_of_top h, interior_stdTri]

/-- The closed triangle with vertices `p`, `q`, `s`, as convex combinations. -/
private def closedTri (p q s : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • p + b • q + c • s}

private lemma convexHull_triple (p q s : ℝ × ℝ × ℝ) : convexHull ℝ {p, q, s} = closedTri p q s := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
    · rintro _ ⟨a, b, c, ha, hb, hc, habc, rfl⟩ _ ⟨a', b', c', ha', hb', hc', habc',
      rfl⟩ t u ht hu htu
      refine ⟨t * a + u * a', t * b + u * b', t * c + u * c', by positivity, by positivity,
        by positivity, by linear_combination t * habc + u * habc' + htu, ?_⟩
      simp only [smul_add, smul_smul, add_smul]; abel
  · rintro _ ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    have hconv := convex_convexHull ℝ ({p, q, s} : Set (ℝ × ℝ × ℝ))
    have hp : p ∈ convexHull ℝ ({p, q, s} : Set (ℝ × ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hq : q ∈ convexHull ℝ ({p, q, s} : Set (ℝ × ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    have hs : s ∈ convexHull ℝ ({p, q, s} : Set (ℝ × ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
    rcases (add_nonneg ha hb).lt_or_eq with hab | hab
    · have hqp : (a / (a + b)) • p + (b / (a + b)) • q ∈ convexHull ℝ ({p, q, s} : Set _) :=
        hconv hp hq (div_nonneg ha hab.le) (div_nonneg hb hab.le) (by field_simp)
      have := hconv hqp hs (le_of_lt hab) hc habc
      convert this using 1
      simp only [smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hab.ne', mul_div_cancel₀ _ hab.ne']
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      rw [ha0, hb0, hc1]; simpa using hs

/-- The affine map `(x₀, (b, c)) ↦ p + x₀ z + b (q - p) + c (s - p)`. -/
private def triAff {z q' s' : ℝ × ℝ × ℝ} (h : Indep3 z q' s') (p : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ × ℝ) :=
  (triEquiv h).trans (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) p)

private lemma triAff_apply {z q' s' : ℝ × ℝ × ℝ} (h : Indep3 z q' s') (p x : ℝ × ℝ × ℝ) :
    triAff h p x = p + (x.1 • z + x.2.1 • q' + x.2.2 • s') := rfl

private lemma closedTri_eq_image {p q s z : ℝ × ℝ × ℝ} (h : Indep3 z (q - p) (s - p)) :
    closedTri p q s = triAff h p '' (({0} : Set ℝ) ×ˢ stdTri) := by
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    refine ⟨(0, b, c), ⟨rfl, hb, hc, by linarith⟩, ?_⟩
    rw [triAff_apply]
    have : a = 1 - b - c := by linarith
    subst this
    simp only [zero_smul, zero_add, smul_sub, sub_smul, one_smul]; abel
  · rintro ⟨⟨x0, b, c⟩, ⟨hx0, hb, hc, hbc⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hx0
    subst hx0
    refine ⟨1 - b - c, b, c, by linarith, hb, hc, by ring, ?_⟩
    rw [triAff_apply]
    simp only [zero_smul, zero_add, smul_sub, sub_smul, one_smul]; abel

private lemma openTriangle_eq_image {p q s z : ℝ × ℝ × ℝ} (h : Indep3 z (q - p) (s - p)) :
    openTriangle p q s = triAff h p '' (({0} : Set ℝ) ×ˢ stdTriOpen) := by
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    refine ⟨(0, b, c), ⟨rfl, hb, hc, by linarith⟩, ?_⟩
    rw [triAff_apply]
    have : a = 1 - b - c := by linarith
    subst this
    simp only [zero_smul, zero_add, smul_sub, sub_smul, one_smul]; abel
  · rintro ⟨⟨x0, b, c⟩, ⟨hx0, hb, hc, hbc⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hx0
    subst hx0
    refine ⟨1 - b - c, b, c, by linarith, hb, hc, by ring, ?_⟩
    rw [triAff_apply]
    simp only [zero_smul, zero_add, smul_sub, sub_smul, one_smul]; abel

private lemma intrinsicInterior_convexHull_triple {p q s : ℝ × ℝ × ℝ}
    (hc : cross (q - p) (s - p) ≠ 0) :
    intrinsicInterior ℝ (convexHull ℝ {p, q, s}) = openTriangle p q s := by
  set z := cross (q - p) (s - p)
  have hdet : det3 z (q - p) (s - p) ≠ 0 := by
    rw [← det3_cyclic, det3_eq_dot_cross]
    intro h0
    apply hc
    have : dot z z = 0 := h0
    simp only [dot] at this
    have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2]
    have h2 : z.2.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2]
    have h3 : z.2.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have h := indep3_of_det hdet
  rw [convexHull_triple, closedTri_eq_image h, ContinuousAffineEquiv.intrinsicInterior_image,
    intrinsicInterior_prod_eq, intrinsicInterior_singleton, intrinsicInterior_stdTri,
    openTriangle_eq_image h]

private lemma tight3_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {w : ℝ × ℝ × ℝ} (hw : w ∈ vertices n)
    (ht : Tight n 3 w) : w = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) ∨ w = ((1 : ℝ), (n : ℝ) - 1,
      (0 : ℝ)) ∨ w = ((n : ℝ), (n : ℝ), (0 : ℝ)) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  unfold vertices at hw
  rw [ite_eq_right hne] at hw
  simp only [Set.mem_range, Fin.exists_fin_succ, oddVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val] at ht; nlinarith
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
private lemma tight3_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) {w : ℝ × ℝ × ℝ} (hw : w ∈ vertices n)
    (ht : Tight n 3 w) : w = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) ∨ w = ((1 : ℝ), (n : ℝ) - 1,
      (0 : ℝ)) ∨ w = ((n : ℝ), (n : ℝ), (0 : ℝ)) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  unfold vertices at hw
  rw [ite_eq_left he] at hw
  simp only [Set.mem_range, Fin.exists_fin_succ, evenVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val] at ht; nlinarith
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val] at ht; nlinarith
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val] at ht; nlinarith
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
private lemma tight0_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {w : ℝ × ℝ × ℝ} (hw : w ∈ vertices n)
    (ht : Tight n 0 w) : w = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)) ∨ w = ((1 : ℝ), (n : ℝ) - 1,
      (0 : ℝ)) ∨ w = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  unfold vertices at hw
  rw [ite_eq_right hne] at hw
  simp only [Set.mem_range, Fin.exists_fin_succ, oddVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val_zero] at ht; nlinarith
private lemma tight1_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {w : ℝ × ℝ × ℝ} (hw : w ∈ vertices n)
    (ht : Tight n 1 w) : w = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)) ∨ w = ((1 : ℝ), (n : ℝ) - 1,
      (0 : ℝ)) ∨ w = ((n : ℝ), (n : ℝ), (0 : ℝ)) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  unfold vertices at hw
  rw [ite_eq_right hne] at hw
  simp only [Set.mem_range, Fin.exists_fin_succ, oddVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht; nlinarith
  · exact Or.inr (Or.inr rfl)
private lemma tight2_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {w : ℝ × ℝ × ℝ} (hw : w ∈ vertices n)
    (ht : Tight n 2 w) : w = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)) ∨ w = ((1 : ℝ), (1 : ℝ),
      (n : ℝ) - 1) ∨ w = ((n : ℝ), (n : ℝ), (0 : ℝ)) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  unfold vertices at hw
  rw [ite_eq_right hne] at hw
  simp only [Set.mem_range, Fin.exists_fin_succ, oddVertices, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso; simp only [Tight, normals, bounds, dot, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at ht; nlinarith
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ### Facets as triangles -/

private lemma convex_facet (n : ℕ) (i : Fin 5) : Convex ℝ (facet n i) := by
  rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ a b ha hb hab
  refine ⟨convex_convexHull ℝ _ hx hy ha hb hab, ?_⟩
  rw [dot_add_right, dot_smul_right, dot_smul_right, hxi, hyi, ← add_mul, hab, one_mul]

private lemma facet_eq_convexHull {n : ℕ} (hn : 5 ≤ n) {i : Fin 5} (hi : i ∈ facetIndices n)
    {p q s : ℝ × ℝ × ℝ} (hp : p ∈ vertices n) (hq : q ∈ vertices n) (hs : s ∈ vertices n)
    (hpi : Tight n i p) (hqi : Tight n i q) (hsi : Tight n i s)
    (htight : ∀ w ∈ vertices n, Tight n i w → w = p ∨ w = q ∨ w = s) :
    facet n i = convexHull ℝ {p, q, s} := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxi⟩
    rw [rnaPolytope_eq_hull hn, ← coe_vtxs] at hx
    have hm : ∀ w ∈ vtxs n, bounds n i ≤ dot (normals n i) w := fun w hw =>
      (mem_rnaPolytope_iff hn w).mp (vertices_subset hn (coe_vtxs n ▸ hw)) i hi
    have := mem_convexHull_filter_of_dot_eq hx hm hxi
    refine convexHull_mono ?_ this
    intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw
    rcases htight w (coe_vtxs n ▸ hw.1) hw.2 with rfl | rfl | rfl <;> simp
  · refine convexHull_min ?_ (convex_facet n i)
    rintro x (rfl | rfl | rfl)
    · exact ⟨vertices_subset hn hp, hpi⟩
    · exact ⟨vertices_subset hn hq, hqi⟩
    · exact ⟨vertices_subset hn hs, hsi⟩

/-! ### Lattice points -/

private lemma latticePoint_injective : Function.Injective latticePoint := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [latticePoint, Prod.mk.injEq, Int.cast_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private lemma latticePoints_eq_image (S : Set (ℝ × ℝ × ℝ)) :
    latticePoints S = latticePoint '' {z | latticePoint z ∈ S} := by
  ext x
  constructor
  · rintro ⟨hx, z, rfl⟩; exact ⟨z, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨hz, z, rfl⟩

private lemma ncard_latticePoints (S : Set (ℝ × ℝ × ℝ)) :
    (latticePoints S).ncard = {z | latticePoint z ∈ S}.ncard := by
  rw [latticePoints_eq_image, Set.ncard_image_of_injective _ latticePoint_injective]

private lemma latticePoints_finite_of_ncard {S : Set (ℝ × ℝ × ℝ)}
    (h : (latticePoints S).ncard ≠ 0) :
    (latticePoints S).Finite :=
  Set.finite_of_ncard_ne_zero h


/-! ### The distinguished facet and lattice counts -/

private lemma mem_vertices_E {n : ℕ} : ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) ∈ vertices n := by
  unfold vertices; split_ifs
  · exact ⟨4, by simp [evenVertices]⟩
  · exact ⟨2, by simp [oddVertices]⟩

private lemma mem_vertices_D {n : ℕ} : ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) ∈ vertices n := by
  unfold vertices; split_ifs
  · exact ⟨3, by simp [evenVertices]⟩
  · exact ⟨1, by simp [oddVertices]⟩

private lemma mem_vertices_F {n : ℕ} : ((n : ℝ), (n : ℝ), (0 : ℝ)) ∈ vertices n := by
  unfold vertices; split_ifs
  · exact ⟨5, by simp [evenVertices]⟩
  · exact ⟨3, by simp [oddVertices]⟩

private lemma mem_vertices_a {n : ℕ} (ho : Odd n) : ((1 : ℝ), ((n : ℝ) + 1) / 2,
    (0 : ℝ)) ∈ vertices n := by
  unfold vertices; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  exact ⟨0, by simp [oddVertices]⟩

private lemma three_mem_facetIndices (n : ℕ) : (3 : Fin 5) ∈ facetIndices n := by
  unfold facetIndices; split_ifs <;> simp

private lemma facet_three_eq {n : ℕ} (hn : 5 ≤ n) :
    facet n 3 = convexHull ℝ {((1 : ℝ), (1 : ℝ), (n : ℝ) - 1), ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} := by
  refine facet_eq_convexHull hn (three_mem_facetIndices n) mem_vertices_E mem_vertices_D
    mem_vertices_F (by simp only [Tight, normals, bounds, dot, Matrix.cons_val]; ring)
    (by simp only [Tight, normals, bounds, dot, Matrix.cons_val]; ring)
    (by simp only [Tight, normals, bounds, dot, Matrix.cons_val]; ring) fun w hw ht => ?_
  rcases Nat.even_or_odd n with he | ho
  · exact tight3_even hn he hw ht
  · exact tight3_odd hn ho hw ht

private theorem distinguishedFacet_eq {n : ℕ} (hn : 5 ≤ n) : distinguishedFacet n = facet n 3 := by
  rw [facet_three_eq hn]; rfl

private theorem latticePoints_intrinsicInterior_distinguishedFacet {n : ℕ} (hn : 5 ≤ n) :
    latticePoints (intrinsicInterior ℝ (distinguishedFacet n)) = ∅ := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : cross (((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) - ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (((n : ℝ), (n : ℝ), (0 : ℝ)) - ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)) ≠ 0 := by
    intro h
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.snd_zero] at h3
    nlinarith
  rw [distinguishedFacet, intrinsicInterior_convexHull_triple hc, latticePoints_eq_image,
    lattice_openTriangle_DEF_eq_empty hn, Set.image_empty]

private lemma cast_count_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (((n - 3) ^ 2 / 4 : ℕ) : ℚ) = ((n : ℚ) - 3) ^ 2 / 4 ∧ (n - 3) ^ 2 / 4 ≠ 0 := by
  obtain ⟨k, rfl⟩ := ho
  have hk : 2 ≤ k := by omega
  have e : (2 * k + 1 - 3) ^ 2 / 4 = (k - 1) ^ 2 := by
    rw [show 2 * k + 1 - 3 = 2 * (k - 1) by omega, mul_pow]
    norm_num
  rw [e]
  refine ⟨?_, pow_ne_zero 2 (by omega)⟩
  rw [Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast; ring

private lemma cast_frontier_count {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (((3 * n ^ 2 - 8 * n + 13) / 4 : ℕ) : ℚ) = (3 * (n : ℚ) ^ 2 - 8 * (n : ℚ) + 13) / 4 ∧
      (3 * n ^ 2 - 8 * n + 13) / 4 ≠ 0 := by
  obtain ⟨k, rfl⟩ := ho
  have h1 : 8 * (2 * k + 1) ≤ 3 * (2 * k + 1) ^ 2 := by nlinarith
  have h2 : k ≤ 3 * k ^ 2 := by nlinarith
  have e : 3 * (2 * k + 1) ^ 2 - 8 * (2 * k + 1) + 13 = 4 * (3 * k ^ 2 - k + 2) := by
    zify [h1, h2]; ring
  rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨?_, by omega⟩
  rw [Nat.cast_add, Nat.cast_sub h2]
  push_cast; ring

private lemma count_of_triangle {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) {i : Fin 5} {p q s : ℝ × ℝ × ℝ}
    (hF : facet n i = convexHull ℝ {p, q, s}) (hc : cross (q - p) (s - p) ≠ 0)
    (hcount : {z : ℤ × ℤ × ℤ | latticePoint z ∈ openTriangle p q s}.ncard = (n - 3) ^ 2 / 4) :
    (latticePoints (intrinsicInterior ℝ (facet n i))).Finite ∧
      ((latticePoints (intrinsicInterior ℝ (facet n i))).ncard : ℚ) = ((n : ℚ) - 3) ^ 2 / 4 := by
  obtain ⟨hcast, hne⟩ := cast_count_odd hn ho
  have hN : (latticePoints (intrinsicInterior ℝ (facet n i))).ncard = (n - 3) ^ 2 / 4 := by
    rw [ncard_latticePoints, hF, intrinsicInterior_convexHull_triple hc, hcount]
  exact ⟨latticePoints_finite_of_ncard (hN ▸ hne), by rw [hN, hcast]⟩

private theorem odd_facet_counts {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    ∀ F ∈ facets n, F ≠ distinguishedFacet n →
      (latticePoints (intrinsicInterior ℝ F)).Finite ∧
      ((latticePoints (intrinsicInterior ℝ F)).ncard : ℚ) = ((n : ℚ) - 3) ^ 2 / 4 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  obtain ⟨c1, c2, c3⟩ := ncard_lattice_openTriangle_of_odd hn ho
  intro F hF hFd
  rw [facets_eq hn] at hF
  obtain ⟨i, hi, rfl⟩ := hF
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    unfold facetIndices at hi; rw [ite_eq_right hne] at hi; simpa using hi
  rcases hi' with rfl | rfl | rfl | rfl
  · refine count_of_triangle hn ho (facet_eq_convexHull hn hi (mem_vertices_a ho)
      mem_vertices_D mem_vertices_E (by vd) (by vd) (by vd) fun w hw ht => tight0_odd hn ho hw ht)
      ?_ c1
    intro h
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.1) h
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero] at h3
    nlinarith
  · refine count_of_triangle hn ho (facet_eq_convexHull hn hi (mem_vertices_a ho)
      mem_vertices_D mem_vertices_F (by vd) (by vd) (by vd) fun w hw ht => tight1_odd hn ho hw ht)
      ?_ c2
    intro h
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.snd_zero] at h3
    nlinarith
  · refine count_of_triangle hn ho (facet_eq_convexHull hn hi (mem_vertices_a ho)
      mem_vertices_E mem_vertices_F (by vd) (by vd) (by vd) fun w hw ht => tight2_odd hn ho hw ht)
      ?_ c3
    intro h
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.1) h
    simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero] at h3
    nlinarith
  · exact absurd (distinguishedFacet_eq hn).symm hFd

private lemma isClosed_rnaPolytope {n : ℕ} (hn : 5 ≤ n) : IsClosed (rnaPolytope n) := by
  rw [rnaPolytope_eq_hull hn, ← coe_vtxs]
  exact ((vtxs n).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

private lemma affineSpan_rnaPolytope {n : ℕ} (hn : 5 ≤ n) : affineSpan ℝ (rnaPolytope n) = ⊤ := by
  have hne : (rnaPolytope n).Nonempty := by
    obtain ⟨v, hv, -⟩ := exists_min_vertex hn 0
    exact ⟨v, vertices_subset hn hv⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ _))]
  exact Submodule.eq_top_of_finrank_eq ((finrank_rnaPolytope hn).trans finrank_prod3.symm)

private theorem frontier_counts {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (latticePoints (intrinsicFrontier ℝ (rnaPolytope n))).Finite ∧
      ((latticePoints (intrinsicFrontier ℝ (rnaPolytope n))).ncard : ℚ) =
        (3 * (n : ℚ) ^ 2 - 8 * (n : ℚ) + 13) / 4 ∧
      latticePoints (intrinsicFrontier ℝ (rnaPolytope n)) ⊆ countVector '' trees n := by
  obtain ⟨hcast, hne⟩ := cast_frontier_count hn ho
  rw [intrinsicFrontier_eq_frontier_of_top (affineSpan_rnaPolytope hn)]
  have hN : (latticePoints (frontier (rnaPolytope n))).ncard =
      (3 * n ^ 2 - 8 * n + 13) / 4 := by
    rw [ncard_latticePoints, ncard_lattice_frontier_of_odd hn ho]
  refine ⟨latticePoints_finite_of_ncard (hN ▸ hne), by rw [hN, hcast], ?_⟩
  rintro x ⟨hx, z, rfl⟩
  have hxP : latticePoint z ∈ rnaPolytope n :=
    (isClosed_rnaPolytope hn).frontier_subset hx
  obtain ⟨t, ht, htz⟩ := exists_tree_of_lattice hn hxP
  exact ⟨t, ht, htz⟩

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

The source states the interior claim for every choice of parameters (arXiv:0904.3700 v1,
Section 3.2, opening paragraph); this statement adds the hypothesis `θ ≠ 0`.

Source: V. Hower and C. E. Heitsch, "Parametric Analysis of RNA Branching Configurations",
Bulletin of Mathematical Biology 73 (2011), 754–776,
https://doi.org/10.1007/s11538-010-9607-3. Numbering follows "Parametric analysis of RNA
folding", arXiv:0904.3700 v1 (2009), Section 2.1, Equation (3); Section 3.1,
Proposition 3.1.1; Section 3.2, opening paragraph and Proposition 3.2.1; Section 3.3.1,
Proposition 3.3.1 and its following Remark; Sections 3.3.2 and 4,
https://doi.org/10.48550/arXiv.0904.3700. -/
theorem branchingPolytope_description (n : ℕ) (hn : 5 ≤ n) :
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
      ∃ t ∈ trees n, countVector t = v) := by
  have hne_odd : Odd n → ¬ Even n := fun ho => Nat.not_even_iff_odd.mpr ho
  refine ⟨trees_finite n,
    fun t ht => ⟨sum_nonRootCount_int ht, sum_pred_mul_nonRootCount_int ht⟩,
    fun α β t ht => branchingContribution_eq α β ht, fun ho => ?_, fun he => ?_,
    rnaPolytope_eq_halfspaces hn, facets_eq hn, fanRays_eq hn,
    fun F hF => faceNormalCone_eq hn hF,
    ⟨distinguishedFacet_eq hn, latticePoints_intrinsicInterior_distinguishedFacet hn⟩,
    fun ho => ⟨odd_facet_counts hn ho, frontier_counts hn ho⟩,
    fun t ht => special_trees hn ht,
    fun ho => ⟨fun t ht => minimal_iff_odd hn ho ht, minimal_trees_odd hn ho⟩,
    fun he t ht => ⟨not_minimal_of_even hn he ht, even_vertex_trees hn he ht⟩,
    fun θ t _ hθ hint => not_optimal_of_mem_interior hθ hint,
    fun F _ θ hθ t ht hF => optimal_of_mem_intrinsicInterior hθ ht hF,
    fun θ => ?_, fun θ hθ => generic_optimal hn hθ⟩
  · have hv : vertices n = Set.range (oddVertices n) := by
      unfold vertices; rw [ite_eq_right (hne_odd ho)]
    exact ⟨by rw [rnaPolytope_eq_hull hn, hv], by rw [extremePoints_rnaPolytope hn, hv],
      affineIndependent_oddVertices hn⟩
  · have hv : vertices n = Set.range (evenVertices n) := by
      unfold vertices; rw [ite_eq_left he]
    exact ⟨by rw [rnaPolytope_eq_hull hn, hv], by rw [extremePoints_rnaPolytope hn, hv]⟩
  · refine ⟨argminSet n θ, ⟨(mem_faces_iff hn _).mpr ⟨θ, rfl⟩,
      mem_intrinsicInterior_faceNormalCone_argminSet hn θ, rfl,
      fun t ht => optimal_iff_mem_argminSet ht⟩, ?_⟩
    rintro F ⟨-, -, hF, -⟩
    exact hF

end

end WantedExt.Biology.RNABranchingPolytopeWanted
