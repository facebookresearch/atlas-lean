/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The RNA branching polytope and its normal fan

A secondary structure with $n$ helices is modelled by a rooted plane tree with $n$ edges: the
root is the exterior loop, the other vertices are loops and the edges are helices. Write $r$
for the root degree and $d_k$ for the number of non-root vertices with $k$ children. The
count vector of a tree is $(r, d_0, d_1)$, and the RNA polytope $P_n$ is the convex hull of the
count vectors of all plane trees with $n$ edges. This file formalizes Section 3 of Hower and
Heitsch, *Parametric analysis of RNA folding* (arXiv:0904.3700), with the energy model of
Section 2.1. Every statement is proved.

## Main results

- `sum_nonRootCount_add`, `sum_pred_mul_nonRootCount_add`, `loopEnergy_eq`: for every plane
  tree with $n$ edges, $\sum_{k=2}^n d_k = n - d_0 - d_1$ and
  $\sum_{k=2}^n (k-1) d_k = d_0 - r$, so the loop free energy is
  $(c_2 + 2 a_2) n + \theta \cdot (r, d_0, d_1)$.
- `rnaPolytope_eq_convexHull_of_odd`, `rnaPolytope_eq_convexHull_of_even`: the vertices of
  $P_n$ for odd and for even $n \ge 5$.
- `rnaPolytope_eq_branchingInequalities`: for $n \ge 5$, $P_n$ is cut out by four
  inequalities, plus a fifth when $n$ is even.
- `normalCone_rnaPolytope_of_odd`, `normalCone_rnaPolytope_of_even`: for $n \ge 5$, the normal
  cone at each vertex is spanned by the inward normals of the three facets through it.
- `exists_optimal_vertex_of_odd`, `exists_optimal_vertex_of_even`: for $n \ge 5$ and every
  parameter vector, some optimal tree has a vertex of $P_n$ as count vector.
- `exists_lt_of_mem_interior`: for a nonzero parameter vector, a tree whose count vector lies
  in the interior of $P_n$ is never optimal.
- `lattice_openTriangle_DEF_eq_empty`, `ncard_lattice_openTriangle_of_odd`,
  `ncard_lattice_frontier_of_odd`, `exists_tree_of_lattice`: lattice points of the facets
  and of the boundary for odd $n \ge 5$, and every lattice point of $P_n$ for $n \ge 5$ is the
  count vector of a plane tree with $n$ edges.
- `trees_eq_starTree`, `trees_eq_pathTree`, `trees_eq_broomTree`, `ncard_trees_eq_catalan`,
  `nonRootCount_of_minimal_odd`, `nonRootCount_of_nearMinimal_even`,
  `nonRootCount_of_fourWay_even`: the trees at the vertices of $P_n$.

Plane trees reuse the rooted ordered trees `Cslib.Algorithms.Lean.EulerTourTree.Tree` with
vertex labels in `Unit`, and the Catalan count reuses Mathlib's binary trees
`BinaryTree.treesOfNumNodesEq`. Boundaries and interiors are taken in $\mathbb{R}^3$ with its
product topology, and the interior lattice points of a facet are the integer points of the
open triangle on its three vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.RNABranchingPolytope

/-- **Rooted plane tree.** A rooted plane tree is a rooted ordered tree with unlabelled vertices:
a root together with an ordered list of child subtrees, each again a rooted plane tree. It is
the rooted ordered tree type `Cslib.Algorithms.Lean.EulerTourTree.Tree` with vertex labels in
`Unit`.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1. -/
abbrev PlaneTree : Type := Cslib.Algorithms.Lean.EulerTourTree.Tree Unit

/-- **Number of edges of a plane tree.** For a plane tree $T$ with $s$ vertices,
$\operatorname{edges}(T) = s - 1$, where $s$ is `Tree.size`, the number of vertices.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1. -/
def numEdges (t : PlaneTree) : ℕ := t.size - 1

/-- **Root degree.** The root degree $r$ of a plane tree is the number of children of its
root, the length of its list of child subtrees.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1. -/
def rootDegree (t : PlaneTree) : ℕ := t.children.length

/-- **Vertices with a given number of children.** For $k \in \mathbb{N}$ and a plane tree
$T$, the number of vertices of $T$, the root included, that have exactly $k$ children.
Recursively, the tree with child subtrees $T_1, \dots, T_m$ has
$[m = k] + \sum_i \operatorname{numVerticesWithChildren}(k, T_i)$ such vertices.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1 (the counts $d_k$). -/
def numVerticesWithChildren (k : ℕ) : PlaneTree → ℕ
  | .node _ cs => (if cs.length = k then 1 else 0) + (cs.map (numVerticesWithChildren k)).sum

/-- **Loop counts $d_k$.** For $k \in \mathbb{N}$ and a plane tree $T$ with child subtrees
$T_1, \dots, T_r$ of its root, $d_k(T) = \sum_i \operatorname{numVerticesWithChildren}(k, T_i)$
is the number of non-root vertices of $T$ with exactly $k$ children.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1. -/
def nonRootCount (k : ℕ) (t : PlaneTree) : ℕ :=
  (t.children.map (numVerticesWithChildren k)).sum

/-- **Count vector.** The count vector of a plane tree $T$ is
$(r, d_0, d_1) \in \mathbb{R}^3$, with $r$ the root degree and $d_0$, $d_1$ the numbers of
non-root vertices with zero and one children.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1, equation (3). -/
noncomputable def countVector (t : PlaneTree) : ℝ × ℝ × ℝ :=
  ((rootDegree t : ℝ), (nonRootCount 0 t : ℝ), (nonRootCount 1 t : ℝ))

/-- **Single-vertex tree.** The plane tree with one vertex and no edges.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1. -/
def leaf : PlaneTree := .node () []

private def vertexSum (f : ℕ → ℤ) : PlaneTree → ℤ
  | .node _ cs => f cs.length + (cs.map (vertexSum f)).sum

private lemma vertexSum_node (f : ℕ → ℤ) (u : Unit) (cs : List PlaneTree) :
    vertexSum f (.node u cs) = f cs.length + (cs.map (vertexSum f)).sum := by
  rw [vertexSum]

private lemma size_node (u : Unit) (cs : List PlaneTree) :
    Cslib.Algorithms.Lean.EulerTourTree.Tree.size (.node u cs : PlaneTree) =
      1 + (cs.map Cslib.Algorithms.Lean.EulerTourTree.Tree.size).sum := by
  rw [Cslib.Algorithms.Lean.EulerTourTree.Tree.size]

private lemma numV_node (k : ℕ) (u : Unit) (cs : List PlaneTree) :
    numVerticesWithChildren k (.node u cs) =
      (if cs.length = k then 1 else 0) + (cs.map (numVerticesWithChildren k)).sum := by
  rw [numVerticesWithChildren]

private lemma vertexSum_add (f g : ℕ → ℤ) (t : PlaneTree) :
    vertexSum (fun j => f j + g j) t = vertexSum f t + vertexSum g t := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, vertexSum_node, vertexSum_node, List.map_congr_left ih,
      List.sum_map_add]
    ring

private lemma vertexSum_mul (a : ℤ) (f : ℕ → ℤ) (t : PlaneTree) :
    vertexSum (fun j => a * f j) t = a * vertexSum f t := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, vertexSum_node, List.map_congr_left ih, List.sum_map_mul_left]
    ring

private lemma vertexSum_one (t : PlaneTree) :
    vertexSum (fun _ => 1) t = t.size := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, size_node, List.map_congr_left ih]
    push_cast [Nat.cast_list_sum, List.map_map]
    rfl

private lemma sum_map_sub_one (l : List PlaneTree) (g : PlaneTree → ℤ) :
    (l.map fun c => g c - 1).sum = (l.map g).sum - l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

private lemma vertexSum_id (t : PlaneTree) :
    vertexSum (fun j => (j : ℤ)) t = t.size - 1 := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, size_node, List.map_congr_left ih, sum_map_sub_one]
    push_cast [Nat.cast_list_sum, List.map_map]
    simp only [Function.comp_def]
    ring

private lemma vertexSum_ind (k : ℕ) (t : PlaneTree) :
    vertexSum (fun j => if j = k then 1 else 0) t = numVerticesWithChildren k t := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, numV_node, List.map_congr_left ih]
    push_cast [Nat.cast_list_sum, List.map_map, Nat.cast_ite]
    simp only [Function.comp_def]

private lemma vertexSum_const (a : ℤ) (t : PlaneTree) :
    vertexSum (fun _ => a) t = a * t.size := by
  have h := vertexSum_mul a (fun _ => 1) t
  simp only [mul_one] at h
  rw [h, vertexSum_one]

private lemma size_pos' (t : PlaneTree) : 1 ≤ t.size :=
  Cslib.Algorithms.Lean.EulerTourTree.Tree.size_pos t

private lemma numEdges_cast (t : PlaneTree) : (numEdges t : ℤ) = t.size - 1 := by
  have := size_pos' t
  unfold numEdges
  push_cast [Nat.cast_sub this]
  ring

private lemma vertexSum_combo (a b c₀ c₁ c₂ c₃ : ℤ) (t : PlaneTree) :
    vertexSum (fun j => a + b * j + c₀ * (if j = 0 then 1 else 0) +
      c₁ * (if j = 1 then 1 else 0) + c₂ * (if j = 2 then 1 else 0) +
      c₃ * (if j = 3 then 1 else 0)) t =
      a * t.size + b * (t.size - 1) + c₀ * numVerticesWithChildren 0 t +
      c₁ * numVerticesWithChildren 1 t + c₂ * numVerticesWithChildren 2 t +
      c₃ * numVerticesWithChildren 3 t := by
  rw [vertexSum_add, vertexSum_add, vertexSum_add, vertexSum_add, vertexSum_add,
    vertexSum_const, vertexSum_mul, vertexSum_mul, vertexSum_mul, vertexSum_mul, vertexSum_mul,
    vertexSum_id, vertexSum_ind, vertexSum_ind, vertexSum_ind, vertexSum_ind]

private lemma numEdges_node (u : Unit) (cs : List PlaneTree) :
    (numEdges (.node u cs) : ℤ) = (cs.map fun c => (c.size : ℤ)).sum := by
  rw [numEdges_cast, size_node]
  push_cast [Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def]
  ring

private lemma length_le_numEdges (u : Unit) (cs : List PlaneTree) :
    (cs.length : ℤ) ≤ numEdges (.node u cs) := by
  rw [numEdges_node]
  induction cs with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := size_pos' a
    push_cast
    have h : (1 : ℤ) ≤ a.size := by exact_mod_cast this
    linarith

private lemma numEdges_lt_of_mem {u : Unit} {cs : List PlaneTree} {c : PlaneTree} (hc : c ∈ cs) :
    (numEdges c : ℤ) + 1 ≤ numEdges (.node u cs) := by
  rw [numEdges_node, numEdges_cast]
  have hnn : ∀ d ∈ cs, (0 : ℤ) ≤ d.size := fun d _ => by positivity
  induction cs with
  | nil => simp at hc
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 : (0 : ℤ) ≤ (l.map fun c => (c.size : ℤ)).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        positivity)
    rcases List.mem_cons.mp hc with rfl | h
    · linarith
    · have := ih h (fun d hd => hnn d (List.mem_cons_of_mem _ hd))
      have : (0 : ℤ) ≤ a.size := by positivity
      linarith

private lemma vertexSum_mono {f g : ℕ → ℤ} (t : PlaneTree)
    (h : ∀ j : ℕ, (j : ℤ) ≤ numEdges t → f j ≤ g j) : vertexSum f t ≤ vertexSum g t := by
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node r cs ih =>
    rw [vertexSum_node, vertexSum_node]
    have h1 := h cs.length (length_le_numEdges r cs)
    have h2 : (cs.map (vertexSum f)).sum ≤ (cs.map (vertexSum g)).sum := by
      apply List.sum_le_sum
      intro c hc
      apply ih c hc
      intro j hj
      apply h j
      have := numEdges_lt_of_mem (u := r) hc
      linarith
    linarith

/-- Sum of `f` over the non-root vertices, indexed by their numbers of children. -/
private def nonRootSum (f : ℕ → ℤ) (t : PlaneTree) : ℤ := (t.children.map (vertexSum f)).sum

private lemma nonRootSum_mono {f g : ℕ → ℤ} (t : PlaneTree)
    (h : ∀ j : ℕ, (j : ℤ) + 1 ≤ numEdges t → f j ≤ g j) :
    nonRootSum f t ≤ nonRootSum g t := by
  obtain ⟨r, cs⟩ := t
  unfold nonRootSum
  apply List.sum_le_sum
  intro c hc
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node] at hc
  apply vertexSum_mono
  intro j hj
  apply h j
  have := numEdges_lt_of_mem (u := r) hc
  linarith

private lemma nonRootSum_combo (a b c₀ c₁ c₂ c₃ : ℤ) (t : PlaneTree) :
    nonRootSum (fun j => a + b * j + c₀ * (if j = 0 then 1 else 0) +
      c₁ * (if j = 1 then 1 else 0) + c₂ * (if j = 2 then 1 else 0) +
      c₃ * (if j = 3 then 1 else 0)) t =
      a * numEdges t + b * ((numEdges t : ℤ) - rootDegree t) + c₀ * nonRootCount 0 t +
      c₁ * nonRootCount 1 t + c₂ * nonRootCount 2 t + c₃ * nonRootCount 3 t := by
  obtain ⟨r, cs⟩ := t
  have hv := vertexSum_combo a b c₀ c₁ c₂ c₃ (.node r cs)
  rw [vertexSum_node] at hv
  have hk : ∀ k, (numVerticesWithChildren k (.node r cs) : ℤ) =
      (if cs.length = k then 1 else 0) + nonRootCount k (.node r cs) := by
    intro k
    rw [numV_node]
    simp [nonRootCount, Nat.cast_list_sum]
  rw [hk, hk, hk, hk] at hv
  unfold nonRootSum
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node]
  rw [numEdges_cast]
  unfold rootDegree
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node]
  split_ifs at hv <;> linarith

/-! ### Integer constraints on count vectors -/

private lemma rootDegree_pos {t : PlaneTree} (ht : 1 ≤ numEdges t) : 1 ≤ rootDegree t := by
  obtain ⟨r, cs⟩ := t
  unfold rootDegree
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node]
  rcases cs with _ | ⟨c, cs⟩
  · exfalso
    have h0 := numEdges_node r []
    simp only [List.map_nil, List.sum_nil] at h0
    omega
  · simp

private lemma count_ineq₁ (t : PlaneTree) :
    (numEdges t : ℤ) + rootDegree t ≤ 2 * nonRootCount 0 t + nonRootCount 1 t := by
  have h := nonRootSum_combo (-2) 1 2 1 0 0 t
  have hm := nonRootSum_mono (f := fun _ => 0) (g := fun j => -2 + 1 * (j : ℤ) +
      2 * (if j = 0 then 1 else 0) + 1 * (if j = 1 then 1 else 0) +
      0 * (if j = 2 then 1 else 0) + 0 * (if j = 3 then 1 else 0)) t (by
    intro j _
    rcases j with _ | _ | j <;> simp; omega)
  have h0 : nonRootSum (fun _ => 0) t = 0 := by
    have := nonRootSum_combo 0 0 0 0 0 0 t
    simpa using this
  rw [h0, h] at hm
  linarith

private lemma count_ineq₃ (t : PlaneTree) :
    (nonRootCount 0 t : ℤ) - rootDegree t ≤
      ((numEdges t : ℤ) - 2) * (numEdges t - nonRootCount 0 t - nonRootCount 1 t) := by
  set n : ℤ := (numEdges t : ℤ) with hn
  have h := nonRootSum_combo (n - 1) (-1) (-(n - 1)) (-(n - 2)) 0 0 t
  have hm := nonRootSum_mono (f := fun _ => 0) (g := fun j => (n - 1) + (-1) * (j : ℤ) +
      (-(n - 1)) * (if j = 0 then 1 else 0) + (-(n - 2)) * (if j = 1 then 1 else 0) +
      0 * (if j = 2 then 1 else 0) + 0 * (if j = 3 then 1 else 0)) t (by
    intro j hj
    rcases j with _ | _ | j <;> simp <;> (push_cast at hj; linarith))
  have h0 : nonRootSum (fun _ => 0) t = 0 := by
    have := nonRootSum_combo 0 0 0 0 0 0 t
    simpa using this
  rw [h0, h] at hm
  nlinarith

/-! ### Tree families -/

/-- **Star tree.** `starTree n` is the plane tree whose root has $n$ children, each of
them a single vertex; `starTree 0` is the single-vertex tree.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1. -/
def starTree (n : ℕ) : PlaneTree := .node () (List.replicate n leaf)

/-- **Path tree.** `pathTree 0` is the single-vertex tree and `pathTree (k + 1)` is the
plane tree whose root has the single child subtree `pathTree k`.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1. -/
def pathTree : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => .node () [pathTree k]

/-- **Broom tree.** `broomTree n` is the plane tree whose root has one child, and that
child has $n - 1$ children, each of them a single vertex (natural subtraction, so
`broomTree 0` and `broomTree 1` give that child no children).

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1. -/
def broomTree (n : ℕ) : PlaneTree := .node () [.node () (List.replicate (n - 1) leaf)]

private def pathOnTop : ℕ → PlaneTree → PlaneTree
  | 0, t => t
  | k + 1, t => .node () [pathOnTop k t]

private def comb : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => .node () [comb k, leaf]

private lemma vertexSum_leaf (f : ℕ → ℤ) : vertexSum f leaf = f 0 := by
  rw [leaf, vertexSum_node]; simp

private lemma sum_replicate_leaf (f : ℕ → ℤ) (m : ℕ) :
    ((List.replicate m leaf).map (vertexSum f)).sum = m * f 0 := by
  simp [List.map_replicate, List.sum_replicate, vertexSum_leaf]

private lemma vertexSum_pathOnTop (f : ℕ → ℤ) (k : ℕ) (t : PlaneTree) :
    vertexSum f (pathOnTop k t) = k * f 1 + vertexSum f t := by
  induction k with
  | zero => simp [pathOnTop]
  | succ k ih => rw [pathOnTop, vertexSum_node]; simp [ih]; ring

private lemma vertexSum_comb (f : ℕ → ℤ) (k : ℕ) :
    vertexSum f (comb k) = k * f 2 + (k + 1) * f 0 := by
  induction k with
  | zero => simp [comb, vertexSum_leaf]
  | succ k ih => rw [comb, vertexSum_node]; simp [ih, vertexSum_leaf]; ring

private lemma vertexSum_cons_replicate (f : ℕ → ℤ) (u : Unit) (X : PlaneTree) (m : ℕ) :
    vertexSum f (.node u (X :: List.replicate m leaf)) = f (m + 1) + vertexSum f X + m * f 0 := by
  rw [vertexSum_node]
  simp only [List.length_cons, List.length_replicate, List.map_cons, List.sum_cons,
    sum_replicate_leaf]
  ring

private lemma nonRootCount_cast (k : ℕ) (u : Unit) (cs : List PlaneTree) :
    (nonRootCount k (.node u cs) : ℤ) =
      (cs.map (vertexSum fun j => if j = k then 1 else 0)).sum := by
  unfold nonRootCount
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node]
  push_cast [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp [vertexSum_ind]

private lemma stats_cons (X : PlaneTree) (m : ℕ) :
    (numEdges (.node () (X :: List.replicate m leaf)) : ℤ) = vertexSum (fun _ => 1) X + m ∧
    rootDegree (.node () (X :: List.replicate m leaf)) = m + 1 ∧
    (nonRootCount 0 (.node () (X :: List.replicate m leaf)) : ℤ) =
      vertexSum (fun j => if j = 0 then 1 else 0) X + m ∧
    (nonRootCount 1 (.node () (X :: List.replicate m leaf)) : ℤ) =
      vertexSum (fun j => if j = 1 then 1 else 0) X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [numEdges_node]
    simp only [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
      ← vertexSum_one]
    simp [vertexSum_leaf]
  · simp [rootDegree]
  · rw [nonRootCount_cast]
    simp only [List.map_cons, List.sum_cons, sum_replicate_leaf]
    simp
  · rw [nonRootCount_cast]
    simp only [List.map_cons, List.sum_cons, sum_replicate_leaf]
    simp

private lemma exists_tree (n r d₀ d₁ : ℕ) (hr : 1 ≤ r)
    (h : (d₀ + d₁ = n ∧ d₀ = r) ∨ (d₀ + d₁ < n ∧ r + (n - d₀ - d₁) ≤ d₀)) :
    ∃ t, numEdges t = n ∧ rootDegree t = r ∧ nonRootCount 0 t = d₀ ∧
      nonRootCount 1 t = d₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨.node () (pathOnTop d₁ leaf :: List.replicate (r - 1) leaf), ?_⟩
    obtain ⟨e, rd, z, o⟩ := stats_cons (pathOnTop d₁ leaf) (r - 1)
    simp only [vertexSum_pathOnTop, vertexSum_leaf] at e z o
    norm_num at e z o
    refine ⟨?_, by omega, ?_, ?_⟩ <;> omega
  · set m := n - d₀ - d₁ with hm
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    set e := d₀ - r - m with he
    refine ⟨.node () (pathOnTop d₁ (.node () (comb m' :: List.replicate (e + 1) leaf)) ::
      List.replicate (r - 1) leaf), ?_⟩
    obtain ⟨ed, rd, z, o⟩ := stats_cons
      (pathOnTop d₁ (.node () (comb m' :: List.replicate (e + 1) leaf))) (r - 1)
    simp only [vertexSum_pathOnTop, vertexSum_cons_replicate, vertexSum_comb] at ed z o
    norm_num at ed z o
    refine ⟨?_, by omega, ?_, ?_⟩ <;> omega

/-! ### The polytope -/

/-- **Dot product on $\mathbb{R}^3$.** For $\theta = (\theta_1, \theta_2, \theta_3)$ and
$x = (x_1, x_2, x_3)$, $\theta \cdot x = \theta_1 x_1 + \theta_2 x_2 + \theta_3 x_3$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
equation (3). -/
def dot (θ x : ℝ × ℝ × ℝ) : ℝ := θ.1 * x.1 + θ.2.1 * x.2.1 + θ.2.2 * x.2.2

/-- **Branching energy.** For parameters $\theta = (\theta_2, \theta_3, \theta_4)$ and a plane
tree $T$ with count vector $(r, d_0, d_1)$,
$E'(T) = \theta \cdot (r, d_0, d_1) = \theta_2 r + \theta_3 d_0 + \theta_4 d_1$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
equation (3). -/
noncomputable def branchingEnergy (θ : ℝ × ℝ × ℝ) (t : PlaneTree) : ℝ := dot θ (countVector t)

/-- **RNA polytope.** For $n \in \mathbb{N}$, $P_n \subseteq \mathbb{R}^3$ is the convex hull
of the count vectors of all plane trees with exactly $n$ edges.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.1. -/
noncomputable def rnaPolytope (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (countVector '' {t | numEdges t = n})

/-- **Defining inequalities of the RNA polytope.** For $n \in \mathbb{N}$, the set of
$(r, d_0, d_1) \in \mathbb{R}^3$ with $-r + 2 d_0 + d_1 \ge n$, $r \ge 1$,
$r + (1-n) d_0 + (2-n) d_1 \ge 2n - n^2$ and $d_1 \ge 0$, and in addition
$d_0 + d_1 \ge \tfrac{n+2}{2}$ when $n$ is even.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
proof of Proposition 3.1.1. -/
def branchingInequalities (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {x | (n : ℝ) ≤ -x.1 + 2 * x.2.1 + x.2.2 ∧ 1 ≤ x.1 ∧
    2 * (n : ℝ) - n ^ 2 ≤ x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 ∧ 0 ≤ x.2.2 ∧
    (Even n → ((n : ℝ) + 2) / 2 ≤ x.2.1 + x.2.2)}

private lemma convex_branchingInequalities (n : ℕ) : Convex ℝ (branchingInequalities n) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨k1, k2, k3, k4, k5⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  simp only [branchingInequalities, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun he => ?_⟩
  have := h5 he
  have := k5 he
  nlinarith

private lemma countVector_mem {n : ℕ} (hn : 1 ≤ n) {t : PlaneTree} (ht : numEdges t = n) :
    countVector t ∈ branchingInequalities n := by
  have h1 := count_ineq₁ t
  have h3 := count_ineq₃ t
  have hr := rootDegree_pos (t := t) (by omega)
  rw [ht] at h1 h3
  have r1 : ((n : ℝ) + rootDegree t ≤ 2 * nonRootCount 0 t + nonRootCount 1 t) := by
    exact_mod_cast h1
  have r3 : ((nonRootCount 0 t : ℝ) - rootDegree t ≤
      ((n : ℝ) - 2) * (n - nonRootCount 0 t - nonRootCount 1 t)) := by exact_mod_cast h3
  have rr : (1 : ℝ) ≤ rootDegree t := by exact_mod_cast hr
  refine ⟨by simp only [countVector]; linarith, rr, by simp only [countVector]; nlinarith,
    by simp only [countVector]; positivity, fun he => ?_⟩
  obtain ⟨k, rfl⟩ := he
  have : k + 1 ≤ nonRootCount 0 t + nonRootCount 1 t := by omega
  have : ((k : ℝ) + 1 ≤ nonRootCount 0 t + nonRootCount 1 t) := by exact_mod_cast this
  simp only [countVector]
  push_cast
  linarith

private lemma comb_mem_hull4 {a b c d : ℝ × ℝ × ℝ} {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : p + q + r + s = 1) :
    p • a + q • b + r • c + s • d ∈ convexHull ℝ {a, b, c, d} := by
  refine mem_convexHull_of_exists_fintype ![p, q, r, s] ![a, b, c, d] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simpa
  · simp [Fin.sum_univ_four, h1]
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_four]

private lemma comb_mem_hull6 {a b c d e f : ℝ × ℝ × ℝ} {p q r s u v : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : p + q + r + s + u + v = 1) :
    p • a + q • b + r • c + s • d + u • e + v • f ∈ convexHull ℝ {a, b, c, d, e, f} := by
  refine mem_convexHull_of_exists_fintype ![p, q, r, s, u, v] ![a, b, c, d, e, f] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simpa
  · simp [Fin.sum_univ_six, h1]
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_six]

private lemma mem_tetra {n : ℝ} (hn : 4 ≤ n) {x : ℝ × ℝ × ℝ}
    (h1 : n ≤ -x.1 + 2 * x.2.1 + x.2.2) (h2 : 1 ≤ x.1)
    (h3 : 2 * n - n ^ 2 ≤ x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2) (h4 : 0 ≤ x.2.2) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ p + q + r + s = 1 ∧
      x = p • ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) + q • ((1 : ℝ), n - 1, (0 : ℝ)) +
        r • ((1 : ℝ), (1 : ℝ), n - 1) + s • (n, n, (0 : ℝ)) := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  simp only at h1 h2 h3 h4
  have hn1 : 0 < n - 1 := by linarith
  have hn3 : 0 < n - 3 := by linarith
  refine ⟨(x₁ + (1 - n) * x₂ + (2 - n) * x₃ - (2 * n - n ^ 2)) / ((n - 1) * (n - 3) / 2),
    (-x₁ + 2 * x₂ + x₃ - n) / (n - 3), x₃ / (n - 1), (x₁ - 1) / (n - 1),
    by apply div_nonneg <;> nlinarith, by apply div_nonneg <;> linarith,
    by apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, ?_, ?_⟩
  · field_simp
    ring
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma mem_truncated {n : ℝ} (hn : 5 ≤ n) {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsum : p + q + r + s = 1)
    (h5 : p / 2 ≤ q * ((n - 4) / 2) + r * ((n - 2) / 2) + s * ((n - 2) / 2)) :
    p • ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) + q • ((1 : ℝ), n - 1, (0 : ℝ)) +
        r • ((1 : ℝ), (1 : ℝ), n - 1) + s • (n, n, (0 : ℝ)) ∈
      convexHull ℝ {((1 : ℝ), (n + 2) / 2, (0 : ℝ)), ((1 : ℝ), n / 2, (1 : ℝ)),
        ((2 : ℝ), (n + 2) / 2, (0 : ℝ)), ((1 : ℝ), n - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), n - 1),
        (n, n, (0 : ℝ))} := by
  set S := q * ((n - 4) / 2) + r * ((n - 2) / 2) + s * ((n - 2) / 2) with hS
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0
    have := comb_mem_hull6 (a := ((1 : ℝ), (n + 2) / 2, (0 : ℝ)))
      (b := ((1 : ℝ), n / 2, (1 : ℝ))) (c := ((2 : ℝ), (n + 2) / 2, (0 : ℝ)))
      (d := ((1 : ℝ), n - 1, (0 : ℝ))) (e := ((1 : ℝ), (1 : ℝ), n - 1)) (f := (n, n, (0 : ℝ)))
      le_rfl le_rfl le_rfl hq hr hs (by linarith)
    simpa using this
  · have hSpos : 0 < S := by linarith
    have hfac : 0 ≤ 1 - p / (2 * S) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have := comb_mem_hull6 (a := ((1 : ℝ), (n + 2) / 2, (0 : ℝ)))
      (b := ((1 : ℝ), n / 2, (1 : ℝ))) (c := ((2 : ℝ), (n + 2) / 2, (0 : ℝ)))
      (d := ((1 : ℝ), n - 1, (0 : ℝ))) (e := ((1 : ℝ), (1 : ℝ), n - 1)) (f := (n, n, (0 : ℝ)))
      (p := p * q * ((n - 3) / 2) / S) (q := p * r * ((n - 1) / 2) / S)
      (r := p * s * ((n - 1) / 2) / S) (s := q * (1 - p / (2 * S)))
      (u := r * (1 - p / (2 * S))) (v := s * (1 - p / (2 * S)))
      (div_nonneg (mul_nonneg (mul_nonneg hp hq) (by linarith)) hSpos.le)
      (div_nonneg (mul_nonneg (mul_nonneg hp hr) (by linarith)) hSpos.le)
      (div_nonneg (mul_nonneg (mul_nonneg hp hs) (by linarith)) hSpos.le) (mul_nonneg hq hfac)
      (mul_nonneg hr hfac)
      (mul_nonneg hs hfac) (by
        obtain rfl : p = 1 - q - r - s := by linarith
        field_simp
        ring)
    convert this using 1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private lemma vertex_tree {n : ℕ} (r d₀ d₁ : ℕ) (hr : 1 ≤ r)
    (h : (d₀ + d₁ = n ∧ d₀ = r) ∨ (d₀ + d₁ < n ∧ r + (n - d₀ - d₁) ≤ d₀))
    {x : ℝ × ℝ × ℝ} (hx : x = ((r : ℝ), (d₀ : ℝ), (d₁ : ℝ))) :
    ∃ t, numEdges t = n ∧ countVector t = x := by
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_tree n r d₀ d₁ hr h
  exact ⟨t, ht, by rw [hx, countVector, h1, h2, h3]⟩

private lemma mem_of_tree {n : ℕ} {x : ℝ × ℝ × ℝ} (h : ∃ t, numEdges t = n ∧ countVector t = x) :
    x ∈ rnaPolytope n := by
  obtain ⟨t, ht, rfl⟩ := h
  exact subset_convexHull ℝ _ ⟨t, ht, rfl⟩

private lemma rnaPolytope_subset {n : ℕ} (hn : 1 ≤ n) :
    rnaPolytope n ⊆ branchingInequalities n :=
  convexHull_min (by rintro _ ⟨t, ht, rfl⟩; exact countVector_mem hn ht)
    (convex_branchingInequalities n)

local macro "vtx" : tactic => `(tactic| (first | (push_cast; ring) | push_cast))

private lemma odd_trees {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((n : ℝ), (n : ℝ), (0 : ℝ))) := by
  obtain ⟨k, rfl⟩ := ho
  refine ⟨vertex_tree 1 (k + 1) 0 le_rfl (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 1 (2 * k) 0 le_rfl (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 1 1 (2 * k) le_rfl (Or.inl ⟨by omega, rfl⟩) ?_,
    vertex_tree (2 * k + 1) (2 * k + 1) 0 (by omega) (Or.inl ⟨by omega, rfl⟩) ?_⟩ <;>
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vtx

private lemma even_trees {n : ℕ} (hn : 5 ≤ n) (he : Even n) :
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ))) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)) ∧
    (∃ t, numEdges t = n ∧ countVector t = ((n : ℝ), (n : ℝ), (0 : ℝ))) := by
  obtain ⟨k, rfl⟩ := he
  refine ⟨vertex_tree 1 (k + 1) 0 le_rfl (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 1 k 1 le_rfl (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 2 (k + 1) 0 (by omega) (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 1 (k + k - 1) 0 le_rfl (Or.inr ⟨by omega, by omega⟩) ?_,
    vertex_tree 1 1 (k + k - 1) le_rfl (Or.inl ⟨by omega, rfl⟩) ?_,
    vertex_tree (k + k) (k + k) 0 (by omega) (Or.inl ⟨by omega, rfl⟩) ?_⟩ <;>
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try rw [Nat.cast_sub (by omega)]) <;> vtx

private lemma odd_chain {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    rnaPolytope n = convexHull ℝ {((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} ∧ rnaPolytope n = branchingInequalities n := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := rnaPolytope_subset (n := n) (by omega)
  have h2 : branchingInequalities n ⊆ convexHull ℝ {((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} := by
    rintro x ⟨k1, k2, k3, k4, -⟩
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hsum, rfl⟩ := mem_tetra (by linarith) k1 k2 k3 k4
    exact comb_mem_hull4 hp hq hr hs hsum
  obtain ⟨ta, tD, tE, tF⟩ := odd_trees hn ho
  have h3 : convexHull ℝ {((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} ⊆ rnaPolytope n := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_of_tree ta
    · exact mem_of_tree tD
    · exact mem_of_tree tE
    · exact mem_of_tree tF
  exact ⟨subset_antisymm (h1.trans h2) h3, subset_antisymm h1 (h2.trans h3)⟩

private lemma even_chain {n : ℕ} (hn : 5 ≤ n) (he : Even n) :
    rnaPolytope n = convexHull ℝ {((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} ∧ rnaPolytope n = branchingInequalities n := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := rnaPolytope_subset (n := n) (by omega)
  have h2 : branchingInequalities n ⊆ convexHull ℝ {((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} := by
    rintro x ⟨k1, k2, k3, k4, k5⟩
    have k5' := k5 he
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hsum, rfl⟩ := mem_tetra (by linarith) k1 k2 k3 k4
    apply mem_truncated hn' hp hq hr hs hsum
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at k5'
    obtain rfl : s = 1 - p - q - r := by linarith
    nlinarith
  obtain ⟨tA, tB, tC, tD, tE, tF⟩ := even_trees hn he
  have h3 : convexHull ℝ {((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} ⊆ rnaPolytope n := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_of_tree tA
    · exact mem_of_tree tB
    · exact mem_of_tree tC
    · exact mem_of_tree tD
    · exact mem_of_tree tE
    · exact mem_of_tree tF
  exact ⟨subset_antisymm (h1.trans h2) h3, subset_antisymm h1 (h2.trans h3)⟩

/-- **Vertices of the RNA polytope for odd `n`** (Hower–Heitsch, Proposition 3.1.1).
For every odd $n \ge 5$, the RNA polytope $P_n$ is the tetrahedron
$\operatorname{conv}\{(1, \tfrac{n+1}{2}, 0), (1, n-1, 0), (1, 1, n-1), (n, n, 0)\}$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.1.1. -/
theorem rnaPolytope_eq_convexHull_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    rnaPolytope n = convexHull ℝ {((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} :=
  (odd_chain hn ho).1

/-- **Vertices of the RNA polytope for even `n`** (Hower–Heitsch, Proposition 3.1.1).
For every even $n \ge 5$, the RNA polytope $P_n$ is the convex hull of
$(1, \tfrac{n+2}{2}, 0)$, $(1, \tfrac{n}{2}, 1)$, $(2, \tfrac{n+2}{2}, 0)$, $(1, n-1, 0)$,
$(1, 1, n-1)$ and $(n, n, 0)$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.1.1. -/
theorem rnaPolytope_eq_convexHull_of_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) :
    rnaPolytope n = convexHull ℝ {((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} :=
  (even_chain hn he).1

/-- **The RNA polytope is cut out by its inequalities** (Hower–Heitsch, Proposition 3.1.1).
For every $n \ge 5$, the RNA polytope $P_n$ is the set of points $(r, d_0, d_1)$ with
$-r + 2 d_0 + d_1 \ge n$, $r \ge 1$, $r + (1-n) d_0 + (2-n) d_1 \ge 2n - n^2$ and
$d_1 \ge 0$, together with $d_0 + d_1 \ge \tfrac{n+2}{2}$ when $n$ is even.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.1.1 and its proof. -/
theorem rnaPolytope_eq_branchingInequalities {n : ℕ} (hn : 5 ≤ n) :
    rnaPolytope n = branchingInequalities n := by
  rcases Nat.even_or_odd n with he | ho
  · exact (even_chain hn he).2
  · exact (odd_chain hn ho).2

/-! ### Normal cones at the vertices -/

/-- **Normal cone of a set at a point.** For $P \subseteq \mathbb{R}^3$ and
$x \in \mathbb{R}^3$, the set of $\theta \in \mathbb{R}^3$ with
$\theta \cdot x \le \theta \cdot y$ for every $y \in P$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.2, equation (5). -/
def normalCone (P : Set (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {θ | ∀ y ∈ P, dot θ x ≤ dot θ y}

/-- **Cone spanned by three vectors.** For $u, v, w \in \mathbb{R}^3$, the set of
nonnegative combinations $a u + b v + c w$ with $a, b, c \ge 0$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.2. -/
def coneSpan (u v w : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {θ | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ θ = a • u + b • v + c • w}

private lemma dot_comb (a b c : ℝ) (u v w y : ℝ × ℝ × ℝ) :
    dot (a • u + b • v + c • w) y = a * dot u y + b * dot v y + c * dot w y := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma normalCone_eq_coneSpan {P : Set (ℝ × ℝ × ℝ)} {v w₁ w₂ w₃ ρ₁ ρ₂ ρ₃ : ℝ × ℝ × ℝ}
    {c₁ c₂ c₃ : ℝ}
    (hP : ∀ y ∈ P, dot ρ₁ v ≤ dot ρ₁ y ∧ dot ρ₂ v ≤ dot ρ₂ y ∧ dot ρ₃ v ≤ dot ρ₃ y)
    (hw₁ : w₁ ∈ P) (hw₂ : w₂ ∈ P) (hw₃ : w₃ ∈ P) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hdual : ∀ θ : ℝ × ℝ × ℝ, θ = (dot θ (w₁ - v) / c₁) • ρ₁ + (dot θ (w₂ - v) / c₂) • ρ₂ +
      (dot θ (w₃ - v) / c₃) • ρ₃) :
    normalCone P v = coneSpan ρ₁ ρ₂ ρ₃ := by
  have hsub : ∀ θ w : ℝ × ℝ × ℝ, dot θ (w - v) = dot θ w - dot θ v := by
    intro θ w; simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
  ext θ
  constructor
  · intro hθ
    refine ⟨dot θ (w₁ - v) / c₁, dot θ (w₂ - v) / c₂, dot θ (w₃ - v) / c₃, ?_, ?_, ?_, hdual θ⟩
    · exact div_nonneg (by rw [hsub]; linarith [hθ w₁ hw₁]) h₁.le
    · exact div_nonneg (by rw [hsub]; linarith [hθ w₂ hw₂]) h₂.le
    · exact div_nonneg (by rw [hsub]; linarith [hθ w₃ hw₃]) h₃.le
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩ y hy
    obtain ⟨k1, k2, k3⟩ := hP y hy
    rw [dot_comb, dot_comb]
    nlinarith [mul_le_mul_of_nonneg_left k1 ha, mul_le_mul_of_nonneg_left k2 hb,
      mul_le_mul_of_nonneg_left k3 hc]

local macro "rna_dual" : tactic => `(tactic| (
  intro θ; obtain ⟨θ1, θ2, θ3⟩ := θ
  simp only [dot, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring))

local macro "rna_facets" hH:term : tactic => `(tactic| (
  intro y hy; rw [$hH:term] at hy; obtain ⟨k1, k2, k3, k4, k5⟩ := hy
  simp only [dot]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith))

/-- **Normal fan of the RNA polytope for odd `n`** (Hower–Heitsch, Proposition 3.1.1 and
§3.3.2). For every odd $n \ge 5$, the normal cone of $P_n$ at each of its four vertices is
spanned by the inward normals $(-1, 2, 1)$, $(1, 0, 0)$, $(1, 1-n, 2-n)$, $(0, 0, 1)$ of the
three facets through that vertex: at $(1, \tfrac{n+1}{2}, 0)$ by $(-1,2,1), (1,0,0), (0,0,1)$;
at $(1, n-1, 0)$ by $(1,0,0), (1,1-n,2-n), (0,0,1)$; at $(1, 1, n-1)$ by
$(-1,2,1), (1,0,0), (1,1-n,2-n)$; and at $(n, n, 0)$ by $(-1,2,1), (1,1-n,2-n), (0,0,1)$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.1.1 (proof) and Section 3.3.2. -/
theorem normalCone_rnaPolytope_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    normalCone (rnaPolytope n) ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)) =
      coneSpan (-1, 2, 1) (1, 0, 0) (0, 0, 1) ∧
    normalCone (rnaPolytope n) ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) =
      coneSpan (1, 0, 0) (1, 1 - n, 2 - n) (0, 0, 1) ∧
    normalCone (rnaPolytope n) ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) =
      coneSpan (-1, 2, 1) (1, 0, 0) (1, 1 - n, 2 - n) ∧
    normalCone (rnaPolytope n) ((n : ℝ), (n : ℝ), (0 : ℝ)) =
      coneSpan (-1, 2, 1) (1, 1 - n, 2 - n) (0, 0, 1) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e3 : (n : ℝ) - 3 ≠ 0 := by linarith
  obtain ⟨hV, hH⟩ := odd_chain hn ho
  have mem : ∀ x ∈ ({((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)), x ∈ rnaPolytope n := by
    intro x hx; rw [hV]; exact subset_convexHull ℝ _ hx
  have hb : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 3) / 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (w₂ := ((n : ℝ), (n : ℝ), (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := (n : ℝ) - 3) (c₂ := (n : ℝ) - 1) (c₃ := (n : ℝ) - 1) (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith) (by linarith)
      (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((n : ℝ), (n : ℝ), (0 : ℝ)))
      (w₂ := ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := (n : ℝ) - 1) (c₂ := ((n : ℝ) - 1) * ((n : ℝ) - 3) / 2) (c₃ := (n : ℝ) - 1)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith) hb
      (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (w₂ := ((n : ℝ), (n : ℝ), (0 : ℝ))) (w₃ := ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)))
      (c₁ := (n : ℝ) - 3) (c₂ := (n : ℝ) - 1) (c₃ := ((n : ℝ) - 1) * ((n : ℝ) - 3) / 2)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith) (by linarith)
      hb (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (w₂ := ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := (n : ℝ) - 3) (c₂ := ((n : ℝ) - 1) * ((n : ℝ) - 3) / 2) (c₃ := (n : ℝ) - 1)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith) hb
      (by linarith) (by rna_dual)

/-- **Normal fan of the RNA polytope for even `n`** (Hower–Heitsch, Proposition 3.1.1).
For every even $n \ge 5$, the normal cone of $P_n$ at each of its six vertices is spanned by
the inward normals of the three facets through that vertex, taken from $(-1, 2, 1)$,
$(1, 0, 0)$, $(1, 1-n, 2-n)$, $(0, 0, 1)$ and $(0, 1, 1)$: at $(1, \tfrac{n+2}{2}, 0)$ by
$(1,0,0), (0,0,1), (0,1,1)$; at $(1, \tfrac n2, 1)$ by $(-1,2,1), (1,0,0), (0,1,1)$; at
$(2, \tfrac{n+2}{2}, 0)$ by $(-1,2,1), (0,0,1), (0,1,1)$; at $(1, n-1, 0)$ by
$(1,0,0), (1,1-n,2-n), (0,0,1)$; at $(1, 1, n-1)$ by $(-1,2,1), (1,0,0), (1,1-n,2-n)$; and at
$(n, n, 0)$ by $(-1,2,1), (1,1-n,2-n), (0,0,1)$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.1.1 (proof). -/
theorem normalCone_rnaPolytope_of_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) :
    normalCone (rnaPolytope n) ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)) =
      coneSpan (1, 0, 0) (0, 0, 1) (0, 1, 1) ∧
    normalCone (rnaPolytope n) ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)) =
      coneSpan (-1, 2, 1) (1, 0, 0) (0, 1, 1) ∧
    normalCone (rnaPolytope n) ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)) =
      coneSpan (-1, 2, 1) (0, 0, 1) (0, 1, 1) ∧
    normalCone (rnaPolytope n) ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) =
      coneSpan (1, 0, 0) (1, 1 - n, 2 - n) (0, 0, 1) ∧
    normalCone (rnaPolytope n) ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) =
      coneSpan (-1, 2, 1) (1, 0, 0) (1, 1 - n, 2 - n) ∧
    normalCone (rnaPolytope n) ((n : ℝ), (n : ℝ), (0 : ℝ)) =
      coneSpan (-1, 2, 1) (1, 1 - n, 2 - n) (0, 0, 1) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have e2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have e3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have e4 : (n : ℝ) - 4 ≠ 0 := by linarith
  obtain ⟨hV, hH⟩ := even_chain hn he
  have mem : ∀ x ∈ ({((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
      ((n : ℝ), (n : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)), x ∈ rnaPolytope n := by
    intro x hx; rw [hV]; exact subset_convexHull ℝ _ hx
  have he' := he
  obtain ⟨k, hk⟩ := he'
  have hkr : (n : ℝ) = 2 * k := by rw [hk]; push_cast; ring
  have pos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a * b / 2 := fun a b ha hb =>
    div_pos (mul_pos ha hb) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact normalCone_eq_coneSpan (w₁ := ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)))
      (w₂ := ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ))) (w₃ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (c₁ := 1) (c₂ := 1) (c₃ := ((n : ℝ) - 4) / 2)
      (by
        intro y hy; rw [hH] at hy; obtain ⟨k1, k2, k3, k4, k5⟩ := hy
        have := k5 he
        simp only [dot]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) one_pos one_pos
      (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)))
      (w₂ := ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := 1) (c₂ := 1) (c₃ := ((n : ℝ) - 2) / 2)
      (by
        intro y hy; rw [hH] at hy; obtain ⟨k1, k2, k3, k4, k5⟩ := hy
        have := k5 he
        simp only [dot]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) one_pos one_pos
      (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)))
      (w₂ := ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ))) (w₃ := ((n : ℝ), (n : ℝ), (0 : ℝ)))
      (c₁ := 1) (c₂ := 1) (c₃ := ((n : ℝ) - 2) / 2)
      (by
        intro y hy; rw [hH] at hy; obtain ⟨k1, k2, k3, k4, k5⟩ := hy
        have := k5 he
        simp only [dot]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) one_pos one_pos
      (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((n : ℝ), (n : ℝ), (0 : ℝ)))
      (w₂ := ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := (n : ℝ) - 1) (c₂ := ((n : ℝ) - 1) * ((n : ℝ) - 4) / 2) (c₃ := (n : ℝ) - 1)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith)
      (pos _ _ (by linarith) (by linarith)) (by linarith) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (w₂ := ((n : ℝ), (n : ℝ), (0 : ℝ))) (w₃ := ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)))
      (c₁ := (n : ℝ) - 3) (c₂ := (n : ℝ) - 1) (c₃ := ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith) (by linarith)
      (pos _ _ (by linarith) (by linarith)) (by rna_dual)
  · exact normalCone_eq_coneSpan (w₁ := ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)))
      (w₂ := ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) (w₃ := ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1))
      (c₁ := (n : ℝ) - 3) (c₂ := ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2) (c₃ := (n : ℝ) - 1)
      (by rna_facets hH)
      (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp)) (by linarith)
      (pos _ _ (by linarith) (by linarith)) (by linarith) (by rna_dual)

/-! ### Optimal structures -/

private lemma concaveOn_dot (θ : ℝ × ℝ × ℝ) : ConcaveOn ℝ Set.univ (dot θ) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply le_of_eq
  ring

private lemma exists_optimal {n : ℕ} {V : Set (ℝ × ℝ × ℝ)} (hV : rnaPolytope n = convexHull ℝ V)
    (hfin : V.Finite) (hne : V.Nonempty)
    (hreal : ∀ v ∈ V, ∃ t, numEdges t = n ∧ countVector t = v) (θ : ℝ × ℝ × ℝ) :
    ∃ t, numEdges t = n ∧ countVector t ∈ V ∧
      ∀ t', numEdges t' = n → branchingEnergy θ t ≤ branchingEnergy θ t' := by
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image V (dot θ) hfin hne
  obtain ⟨t, ht, rfl⟩ := hreal v hv
  refine ⟨t, ht, hv, fun t' ht' => ?_⟩
  have hmem : countVector t' ∈ convexHull ℝ V := by
    rw [← hV]; exact subset_convexHull ℝ _ ⟨t', ht', rfl⟩
  obtain ⟨w, hw, hle⟩ :=
    (concaveOn_dot θ).exists_le_of_mem_convexHull (Set.subset_univ _) hmem
  exact (hmin w hw).trans hle

/-- **Some optimal structure is a vertex, odd `n`** (Hower–Heitsch, Section 3.1). For every odd
$n \ge 5$ and every parameter vector $\theta \in \mathbb{R}^3$, some plane tree with $n$ edges
whose count vector is one of the four vertices of $P_n$ minimizes the branching energy
$\theta \cdot (r, d_0, d_1)$ among all plane trees with $n$ edges.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.1 (text before Proposition 3.1.1). -/
theorem exists_optimal_vertex_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (θ : ℝ × ℝ × ℝ) :
    ∃ t, numEdges t = n ∧
      countVector t ∈ ({((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ)),
        ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
        ((n : ℝ), (n : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)) ∧
      ∀ t', numEdges t' = n → branchingEnergy θ t ≤ branchingEnergy θ t' := by
  obtain ⟨ta, tD, tE, tF⟩ := odd_trees hn ho
  refine exists_optimal (odd_chain hn ho).1 (Set.toFinite _) ⟨_, Set.mem_insert _ _⟩ ?_ θ
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ta
  · exact tD
  · exact tE
  · exact tF

/-- **Some optimal structure is a vertex, even `n`** (Hower–Heitsch, Section 3.1). For every
even $n \ge 5$ and every parameter vector $\theta \in \mathbb{R}^3$, some plane tree with $n$
edges whose count vector is one of the six vertices of $P_n$ minimizes the branching energy
$\theta \cdot (r, d_0, d_1)$ among all plane trees with $n$ edges.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.1 (text before Proposition 3.1.1). -/
theorem exists_optimal_vertex_of_even {n : ℕ} (hn : 5 ≤ n) (he : Even n) (θ : ℝ × ℝ × ℝ) :
    ∃ t, numEdges t = n ∧
      countVector t ∈ ({((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
        ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)), ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ)),
        ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)), ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1),
        ((n : ℝ), (n : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)) ∧
      ∀ t', numEdges t' = n → branchingEnergy θ t ≤ branchingEnergy θ t' := by
  obtain ⟨tA, tB, tC, tD, tE, tF⟩ := even_trees hn he
  refine exists_optimal (even_chain hn he).1 (Set.toFinite _) ⟨_, Set.mem_insert _ _⟩ ?_ θ
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact tA
  · exact tB
  · exact tC
  · exact tD
  · exact tE
  · exact tF

/-- **Interior structures are never optimal** (Hower–Heitsch, Section 3.2). Let $n \in \mathbb{N}$,
let $T$ be a plane tree whose count vector lies in the topological interior of $P_n$ in
$\mathbb{R}^3$, and let $\theta \ne 0$. Then some plane tree with $n$ edges has strictly smaller
branching energy $\theta \cdot (r, d_0, d_1)$ than $T$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2, first paragraph. -/
theorem exists_lt_of_mem_interior {n : ℕ} {t : PlaneTree}
    (hint : countVector t ∈ interior (rnaPolytope n)) {θ : ℝ × ℝ × ℝ} (hθ : θ ≠ 0) :
    ∃ t', numEdges t' = n ∧ branchingEnergy θ t' < branchingEnergy θ t := by
  set x := countVector t with hx
  have hT : Filter.Tendsto (fun ε : ℝ => x - ε • θ) (nhds 0) (nhds x) := by
    have hc : Continuous (fun ε : ℝ => x - ε • θ) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x - ε • θ ∈ interior (rnaPolytope n) ∧
      ε ∈ Set.Ioi 0 :=
    ((hT.eventually (isOpen_interior.mem_nhds hint)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨ε, hmem, hε⟩ := hev.exists
  obtain ⟨c, ⟨t', ht', rfl⟩, hle⟩ := (concaveOn_dot θ).exists_le_of_mem_convexHull
    (Set.subset_univ _) (interior_subset hmem)
  refine ⟨t', ht', ?_⟩
  have hpos : 0 < dot θ θ := by
    obtain ⟨a, b, c⟩ := θ
    simp only [dot]
    by_contra h
    apply hθ
    have sa := mul_self_nonneg a
    have sb := mul_self_nonneg b
    have sc := mul_self_nonneg c
    have ha : a * a = 0 := by linarith
    have hb : b * b = 0 := by linarith
    have hc : c * c = 0 := by linarith
    simp [mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc]
  have hshift : dot θ (x - ε • θ) = dot θ x - ε * dot θ θ := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hε' : (0 : ℝ) < ε := hε
  unfold branchingEnergy
  nlinarith

/-! ### The energy model -/

private lemma nonRootSum_add (f g : ℕ → ℤ) (t : PlaneTree) :
    nonRootSum (fun j => f j + g j) t = nonRootSum f t + nonRootSum g t := by
  unfold nonRootSum
  rw [List.map_congr_left (fun c _ => vertexSum_add f g c), List.sum_map_add]

private lemma nonRootSum_mul (a : ℤ) (f : ℕ → ℤ) (t : PlaneTree) :
    nonRootSum (fun j => a * f j) t = a * nonRootSum f t := by
  unfold nonRootSum
  rw [List.map_congr_left (fun c _ => vertexSum_mul a f c), List.sum_map_mul_left]

private lemma nonRootSum_zero (t : PlaneTree) : nonRootSum (fun _ => 0) t = 0 := by
  simpa using nonRootSum_combo 0 0 0 0 0 0 t

private lemma nonRootSum_finset_sum (s : Finset ℕ) (g : ℕ → ℕ → ℤ) (t : PlaneTree) :
    nonRootSum (fun j => ∑ k ∈ s, g k j) t = ∑ k ∈ s, nonRootSum (g k) t := by
  induction s using Finset.induction_on with
  | empty => simpa using nonRootSum_zero t
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [nonRootSum_add, ih]

private lemma nonRootSum_congr {f g : ℕ → ℤ} (t : PlaneTree)
    (h : ∀ j : ℕ, (j : ℤ) + 1 ≤ numEdges t → f j = g j) : nonRootSum f t = nonRootSum g t :=
  le_antisymm (nonRootSum_mono t fun j hj => (h j hj).le)
    (nonRootSum_mono t fun j hj => (h j hj).ge)

private lemma nonRootSum_ind (k : ℕ) (t : PlaneTree) :
    nonRootSum (fun j => if j = k then 1 else 0) t = nonRootCount k t := by
  obtain ⟨r, cs⟩ := t
  rw [nonRootCount_cast]
  rfl

private lemma sum_count_int (t : PlaneTree) :
    ∑ k ∈ Finset.Icc 2 (numEdges t), (nonRootCount k t : ℤ) =
      numEdges t - nonRootCount 0 t - nonRootCount 1 t := by
  have h1 : ∑ k ∈ Finset.Icc 2 (numEdges t), (nonRootCount k t : ℤ) =
      nonRootSum (fun j => ∑ k ∈ Finset.Icc 2 (numEdges t), if j = k then 1 else 0) t := by
    rw [nonRootSum_finset_sum]
    simp only [nonRootSum_ind]
  rw [h1, nonRootSum_congr t (g := fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
    (-1) * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
    0 * (if j = 3 then 1 else 0)), nonRootSum_combo]
  · ring
  · intro j hj
    rw [Finset.sum_ite_eq]
    rcases j with _ | _ | j <;> simp [Finset.mem_Icc]; omega

private lemma sum_pred_count_int (t : PlaneTree) :
    ∑ k ∈ Finset.Icc 2 (numEdges t), ((k : ℤ) - 1) * nonRootCount k t =
      nonRootCount 0 t - rootDegree t := by
  have h1 : ∑ k ∈ Finset.Icc 2 (numEdges t), ((k : ℤ) - 1) * nonRootCount k t =
      nonRootSum (fun j => ∑ k ∈ Finset.Icc 2 (numEdges t),
        if j = k then ((k : ℤ) - 1) else 0) t := by
    rw [nonRootSum_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun j => if j = k then ((k : ℤ) - 1) else 0) =
        (fun j => ((k : ℤ) - 1) * (if j = k then 1 else 0)) from
        funext fun j => by split_ifs <;> simp, nonRootSum_mul, nonRootSum_ind]
  rw [h1, nonRootSum_congr t (g := fun j => -1 + 1 * (j : ℤ) + 1 * (if j = 0 then 1 else 0) +
    0 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
    0 * (if j = 3 then 1 else 0)), nonRootSum_combo]
  · ring
  · intro j hj
    rw [Finset.sum_ite_eq]
    rcases j with _ | _ | j <;> simp [Finset.mem_Icc]; omega

/-- **Sum of the multiloop counts** (Hower–Heitsch, Section 2.1). For every plane tree $T$ with
$n$ edges, $\sum_{k=2}^{n} d_k + d_0 + d_1 = n$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1 (the two relations stated after the free-energy display). -/
theorem sum_nonRootCount_add (t : PlaneTree) :
    ∑ k ∈ Finset.Icc 2 (numEdges t), nonRootCount k t + nonRootCount 0 t + nonRootCount 1 t =
      numEdges t := by
  have h := sum_count_int t
  have h2 : ((∑ k ∈ Finset.Icc 2 (numEdges t), nonRootCount k t : ℕ) : ℤ) =
      numEdges t - nonRootCount 0 t - nonRootCount 1 t := by push_cast; exact h
  omega

/-- **Weighted sum of the multiloop counts** (Hower–Heitsch, Section 2.1). For every plane tree
$T$ with $n$ edges and root degree $r$, $\sum_{k=2}^{n} (k-1) d_k + r = d_0$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1 (the two relations stated after the free-energy display). -/
theorem sum_pred_mul_nonRootCount_add (t : PlaneTree) :
    ∑ k ∈ Finset.Icc 2 (numEdges t), (k - 1) * nonRootCount k t + rootDegree t =
      nonRootCount 0 t := by
  have h := sum_pred_count_int t
  have h2 : ((∑ k ∈ Finset.Icc 2 (numEdges t), (k - 1) * nonRootCount k t : ℕ) : ℤ) =
      nonRootCount 0 t - rootDegree t := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega)]
    simp
  omega

/-- **Loop free energy of a plane tree.** For parameters $a_0, a_1, a_2, a_3, c_2$ and a plane
tree $T$ with $n$ edges, root degree $r$ and counts $d_k$,
$E(T) = a_3 r + a_0 d_0 + a_1 d_1 + \sum_{k=2}^{n} (c_2 + a_2 (k+1)) d_k$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1, free-energy display. -/
noncomputable def loopEnergy (a₀ a₁ a₂ a₃ c₂ : ℝ) (t : PlaneTree) : ℝ :=
  a₃ * rootDegree t + a₀ * nonRootCount 0 t + a₁ * nonRootCount 1 t +
    ∑ k ∈ Finset.Icc 2 (numEdges t), (c₂ + a₂ * (k + 1)) * nonRootCount k t

/-- **Reduction to the branching energy** (Hower–Heitsch, Section 2.1). For all parameters
$a_0, a_1, a_2, a_3, c_2$ and every plane tree $T$ with $n$ edges,
$E(T) = (c_2 + 2 a_2) n + \theta \cdot (r, d_0, d_1)$ with
$\theta = (a_3 - a_2, a_0 - c_2 - a_2, a_1 - c_2 - 2 a_2)$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 2.1, free-energy display and equation (3). -/
theorem loopEnergy_eq (a₀ a₁ a₂ a₃ c₂ : ℝ) (t : PlaneTree) :
    loopEnergy a₀ a₁ a₂ a₃ c₂ t = (c₂ + 2 * a₂) * numEdges t +
      branchingEnergy (a₃ - a₂, a₀ - c₂ - a₂, a₁ - c₂ - 2 * a₂) t := by
  have i1 : ∑ k ∈ Finset.Icc 2 (numEdges t), (nonRootCount k t : ℝ) =
      numEdges t - nonRootCount 0 t - nonRootCount 1 t := by exact_mod_cast sum_count_int t
  have i2 : ∑ k ∈ Finset.Icc 2 (numEdges t), ((k : ℝ) - 1) * nonRootCount k t =
      nonRootCount 0 t - rootDegree t := by exact_mod_cast sum_pred_count_int t
  have hsplit : ∑ k ∈ Finset.Icc 2 (numEdges t), (c₂ + a₂ * ((k : ℝ) + 1)) * nonRootCount k t =
      (c₂ + 2 * a₂) * ∑ k ∈ Finset.Icc 2 (numEdges t), (nonRootCount k t : ℝ) +
        a₂ * ∑ k ∈ Finset.Icc 2 (numEdges t), ((k : ℝ) - 1) * nonRootCount k t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold loopEnergy branchingEnergy dot countVector
  rw [hsplit, i1, i2]
  ring

/-! ### Trees at the vertices -/

private lemma vertexSum_nonneg {f : ℕ → ℤ} (hf : ∀ j, 0 ≤ f j) (t : PlaneTree) :
    0 ≤ vertexSum f t := by
  have h := vertexSum_mono (f := fun _ => 0) (g := f) t (fun j _ => hf j)
  rwa [vertexSum_const, zero_mul] at h

private lemma eq_zero_of_sum_eq_zero {g : PlaneTree → ℤ} :
    ∀ l : List PlaneTree, (∀ c ∈ l, 0 ≤ g c) → (l.map g).sum = 0 → ∀ c ∈ l, g c = 0
  | [], _, _, c, hc => by simp at hc
  | a :: l, hnn, hs, c, hc => by
    simp only [List.map_cons, List.sum_cons] at hs
    have ha := hnn a (by simp)
    have hl : 0 ≤ (l.map g).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact hnn d (List.mem_cons_of_mem _ hd))
    rcases List.mem_cons.mp hc with rfl | h
    · linarith
    · exact eq_zero_of_sum_eq_zero l (fun d hd => hnn d (List.mem_cons_of_mem _ hd))
        (by linarith) c h

private lemma vertexSum_eq_zero {f : ℕ → ℤ} (hf : ∀ j, 0 ≤ f j) {u : Unit} {cs : List PlaneTree}
    (h : vertexSum f (.node u cs) = 0) : f cs.length = 0 ∧ ∀ c ∈ cs, vertexSum f c = 0 := by
  rw [vertexSum_node] at h
  have h1 := hf cs.length
  have h2 : 0 ≤ (cs.map (vertexSum f)).sum :=
    List.sum_nonneg (by
      intro x hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      exact vertexSum_nonneg hf d)
  refine ⟨by linarith, eq_zero_of_sum_eq_zero cs (fun c _ => vertexSum_nonneg hf c) (by linarith)⟩

private lemma cv_eq {t : PlaneTree} {a b c : ℝ} (h : countVector t = (a, b, c)) :
    (rootDegree t : ℝ) = a ∧ (nonRootCount 0 t : ℝ) = b ∧ (nonRootCount 1 t : ℝ) = c := by
  simpa [countVector, Prod.ext_iff] using h

private lemma single_child {t : PlaneTree} (h : rootDegree t = 1) :
    ∃ u c, t = .node u [c] := by
  obtain ⟨u, cs⟩ := t
  unfold rootDegree at h
  simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node] at h
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h
  exact ⟨u, c, rfl⟩

private lemma single_child_stats (u : Unit) (c : PlaneTree) :
    (numEdges (.node u [c]) : ℤ) = c.size ∧
    (∀ k, (nonRootCount k (.node u [c]) : ℤ) = vertexSum (fun j => if j = k then 1 else 0) c) ∧
    ∀ f, nonRootSum f (.node u [c]) = vertexSum f c := by
  refine ⟨by rw [numEdges_node]; simp, fun k => by rw [nonRootCount_cast]; simp,
    fun f => by simp [nonRootSum]⟩

private lemma eq_leaf {u : Unit} {cs : List PlaneTree} (h : cs = []) :
    (.node u cs : PlaneTree) = leaf := by
  subst h; rfl

private lemma vertexSum_size (t : PlaneTree) :
    vertexSum (fun j => 1 + 0 * (j : ℤ) + 0 * (if j = 0 then 1 else 0) +
      0 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0)) t = t.size := by
  rw [vertexSum_combo]; ring

/-- **The all-hairpin tree is unique** (Hower–Heitsch, Section 3.3.1). For every $n$, the only
plane tree with $n$ edges and count vector $(n, n, 0)$ is `starTree n`, whose root has $n$
leaf children.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1 and the Remark after Proposition 3.3.1. -/
theorem trees_eq_starTree (n : ℕ) :
    {t | numEdges t = n ∧ countVector t = ((n : ℝ), (n : ℝ), (0 : ℝ))} = {starTree n} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hc⟩
    obtain ⟨hr, -, -⟩ := cv_eq hc
    have hr' : rootDegree t = n := by exact_mod_cast hr
    obtain ⟨u, cs⟩ := t
    unfold rootDegree at hr'
    simp only [Cslib.Algorithms.Lean.EulerTourTree.Tree.children_node] at hr'
    have he := numEdges_node u cs
    rw [ht] at he
    have hsz : ∀ c ∈ cs, (c.size : ℤ) - 1 = 0 := by
      apply eq_zero_of_sum_eq_zero cs (fun c _ => by have := size_pos' c; omega)
      rw [sum_map_sub_one]
      omega
    have hleaf : ∀ c ∈ cs, c = leaf := by
      intro c hc
      have h1 := hsz c hc
      obtain ⟨u', cs'⟩ := c
      have h2 := length_le_numEdges u' cs'
      rw [numEdges_cast] at h2
      exact eq_leaf (List.eq_nil_of_length_eq_zero (by omega))
    unfold starTree
    congr
    exact List.eq_replicate_iff.mpr ⟨hr', hleaf⟩
  · rintro rfl
    have st := stats_cons leaf (n - 1)
    rcases n with _ | n
    · refine ⟨by rw [numEdges, starTree, List.replicate_zero, size_node]; simp, ?_⟩
      simp [countVector, starTree, rootDegree, nonRootCount]
    · have hs : starTree (n + 1) = .node () (leaf :: List.replicate n leaf) := rfl
      rw [hs]
      obtain ⟨e, r, z, o⟩ := stats_cons leaf n
      simp only [vertexSum_leaf] at e z o
      norm_num at e z o
      have z' : nonRootCount 0 (.node () (leaf :: List.replicate n leaf)) = n + 1 := by omega
      have o' : nonRootCount 1 (.node () (leaf :: List.replicate n leaf)) = 0 := by omega
      refine ⟨by omega, ?_⟩
      simp only [countVector, r, z', o']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vtx


private lemma leaf_size : (leaf : PlaneTree).size = 1 := by
  rw [leaf, size_node]; simp

private lemma pathTree_eq (k : ℕ) : pathTree k = pathOnTop k leaf := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pathTree, pathOnTop, ih]

private lemma node_single_stats (X : PlaneTree) :
    (numEdges (.node () [X]) : ℤ) = vertexSum (fun _ => 1) X ∧ rootDegree (.node () [X]) = 1 ∧
    (nonRootCount 0 (.node () [X]) : ℤ) = vertexSum (fun j => if j = 0 then 1 else 0) X ∧
    (nonRootCount 1 (.node () [X]) : ℤ) = vertexSum (fun j => if j = 1 then 1 else 0) X := by
  obtain ⟨e, d, -⟩ := single_child_stats () X
  exact ⟨by rw [e, vertexSum_one], rfl, d 0, d 1⟩

private lemma eq_pathTree {t : PlaneTree}
    (h : vertexSum (fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
      (-1) * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0)) t = 0) : t = pathTree (numEdges t) := by
  have hg : ∀ j : ℕ, (0 : ℤ) ≤ 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
      (-1) * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0) := by
    intro j; rcases j with _ | _ | j <;> simp
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node u cs ih =>
    obtain ⟨h1, h2⟩ := vertexSum_eq_zero hg h
    rcases cs with _ | ⟨c, _ | ⟨d, l⟩⟩
    · have : numEdges (.node u ([] : List PlaneTree)) = 0 := by
        have := numEdges_node u []; simp at this; omega
      rw [this]; rfl
    · have hc := ih c (by simp) (h2 c (by simp))
      have he : numEdges (.node u [c]) = numEdges c + 1 := by
        have h3 := numEdges_node u [c]
        have h4 := numEdges_cast c
        simp at h3; omega
      rw [he, pathTree, ← hc]
    · simp at h1

/-- **The single stem is unique** (Hower–Heitsch, Section 3.3.1). For every $n \ge 1$, the only
plane tree with $n$ edges and count vector $(1, 1, n-1)$ is `pathTree n`, a path with $n$ edges
from the root.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1 and the Remark after Proposition 3.3.1. -/
theorem trees_eq_pathTree {n : ℕ} (hn : 1 ≤ n) :
    {t | numEdges t = n ∧ countVector t = ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)} = {pathTree n} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hc⟩
    obtain ⟨hr, h0, h1⟩ := cv_eq hc
    have hr' : rootDegree t = 1 := by exact_mod_cast hr
    have h0' : nonRootCount 0 t = 1 := by exact_mod_cast h0
    have h1' : nonRootCount 1 t + 1 = n := by
      have : (nonRootCount 1 t : ℝ) + 1 = n := by linarith
      exact_mod_cast this
    have hcombo := nonRootSum_combo 1 0 (-1) (-1) 0 0 t
    obtain ⟨u, c, rfl⟩ := single_child hr'
    obtain ⟨e, -, s⟩ := single_child_stats u c
    rw [s] at hcombo
    have hz := eq_pathTree (t := c) (by rw [hcombo, ht]; omega)
    have hcn : numEdges c + 1 = n := by
      have := numEdges_cast c
      omega
    rw [hz, show n = numEdges c + 1 by omega, pathTree]
  · rintro rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, r, z, o⟩ := node_single_stats (pathOnTop m leaf)
    simp only [vertexSum_pathOnTop, vertexSum_leaf] at e z o
    norm_num at e z o
    have hp : pathTree (m + 1) = .node () [pathOnTop m leaf] := by rw [pathTree, pathTree_eq]
    rw [hp]
    have z' : nonRootCount 0 (.node () [pathOnTop m leaf]) = 1 := by omega
    have o' : nonRootCount 1 (.node () [pathOnTop m leaf]) = m := by omega
    refine ⟨by omega, ?_⟩
    simp only [countVector, r, z', o']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vtx

/-- **The single multiloop is unique** (Hower–Heitsch, Section 3.3.1). For every $n \ge 3$, the
only plane tree with $n$ edges and count vector $(1, n-1, 0)$ is `broomTree n`: one helix in the
exterior loop leading to a single loop with $n$ helices.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.3.1 and the Remark after Proposition 3.3.1. -/
theorem trees_eq_broomTree {n : ℕ} (hn : 3 ≤ n) :
    {t | numEdges t = n ∧ countVector t = ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ))} =
      {broomTree n} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hc⟩
    obtain ⟨hr, h0, h1⟩ := cv_eq hc
    have hr' : rootDegree t = 1 := by exact_mod_cast hr
    have h0' : (nonRootCount 0 t : ℤ) + 1 = n := by
      have : (nonRootCount 0 t : ℝ) + 1 = n := by linarith
      exact_mod_cast this
    have h1' : (nonRootCount 1 t : ℤ) = 0 := by exact_mod_cast h1
    have ht' : (numEdges t : ℤ) = n := by exact_mod_cast ht
    have hcombo := nonRootSum_combo 1 0 (-1) (-1) 0 0 t
    set G : ℕ → ℤ := fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
      (-1) * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0) with hG
    have hGnn : ∀ j, 0 ≤ G j := by intro j; rcases j with _ | _ | j <;> simp [hG]
    have hInn : ∀ j : ℕ, (0 : ℤ) ≤ if j = 1 then 1 else 0 := fun j => by
      split_ifs <;> norm_num
    obtain ⟨u, c, rfl⟩ := single_child hr'
    obtain ⟨e, d, s⟩ := single_child_stats u c
    rw [s] at hcombo
    have hv : vertexSum G c = 1 := by rw [hcombo]; linarith
    have hd1 : vertexSum (fun j => if j = 1 then 1 else 0) c = 0 := by rw [← d 1]; exact h1'
    have hsc : (c.size : ℤ) = n := by rw [← e]; exact ht'
    obtain ⟨u', cs⟩ := c
    have hsz := size_node u' cs
    simp only [vertexSum_node] at hv hd1
    have hgs : 0 ≤ (cs.map (vertexSum G)).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact vertexSum_nonneg hGnn w)
    have his : 0 ≤ (cs.map (vertexSum fun j => if j = 1 then 1 else 0)).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact vertexSum_nonneg hInn w)
    rcases cs with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at hsz; omega
    · rw [show (if [x].length = 1 then (1 : ℤ) else 0) = 1 by simp] at hd1
      linarith
    · have hG2 : G (x :: y :: l).length = 1 := by simp [hG]
      rw [hG2] at hv
      rw [show (if (x :: y :: l).length = 1 then (1 : ℤ) else 0) = 0 by simp] at hd1
      have hleaf : ∀ z ∈ x :: y :: l, z = leaf := by
        intro z hz
        have hg0 := eq_zero_of_sum_eq_zero _ (fun w _ => vertexSum_nonneg hGnn w)
          (by linarith) z hz
        have hi0 := eq_zero_of_sum_eq_zero _ (fun w _ => vertexSum_nonneg hInn w)
          (by linarith) z hz
        have hsum := vertexSum_add G (fun j => if j = 1 then 1 else 0) z
        rw [hg0, hi0, add_zero] at hsum
        obtain ⟨u'', cs''⟩ := z
        obtain ⟨hz0, -⟩ := vertexSum_eq_zero (f := fun j => G j + if j = 1 then 1 else 0)
          (fun j => add_nonneg (hGnn j) (hInn j)) hsum
        refine eq_leaf (List.eq_nil_of_length_eq_zero ?_)
        by_contra hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hk] at hz0
        rcases k with _ | k <;> simp [hG] at hz0
      have hsizes : ((x :: y :: l).map Cslib.Algorithms.Lean.EulerTourTree.Tree.size).sum =
          (x :: y :: l).length := by
        rw [List.map_congr_left (g := fun _ => 1) (fun z hz => by rw [hleaf z hz, leaf_size]),
          List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
      rw [hsizes] at hsz
      have hrep : x :: y :: l = List.replicate (n - 1) leaf :=
        List.eq_replicate_iff.mpr ⟨by omega, hleaf⟩
      rw [hrep]
      cases u
      cases u'
      rfl
  · rintro rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨e, r, z, o⟩ := node_single_stats (.node () (List.replicate (m + 2) leaf))
    simp only [vertexSum_node, List.length_replicate, sum_replicate_leaf] at e z o
    norm_num at e z o
    have hb : broomTree (m + 3) = .node () [.node () (List.replicate (m + 2) leaf)] := rfl
    rw [hb]
    have z' : nonRootCount 0 (.node () [.node () (List.replicate (m + 2) leaf)]) = m + 2 := by
      omega
    have o' : nonRootCount 1 (.node () [.node () (List.replicate (m + 2) leaf)]) = 0 := by
      omega
    refine ⟨by omega, ?_⟩
    simp only [countVector, r, z', o']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vtx


private def toPlane : BinaryTree Unit → PlaneTree
  | .nil => leaf
  | .node _ l r => .node () [toPlane l, toPlane r]

private lemma vertexSum_toPlane (f : ℕ → ℤ) (b : BinaryTree Unit) :
    vertexSum f (toPlane b) = b.numNodes * f 2 + (b.numNodes + 1) * f 0 := by
  induction b with
  | nil => simp [toPlane, vertexSum_leaf, BinaryTree.numNodes]
  | node x l r ihl ihr =>
    rw [toPlane, vertexSum_node]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ihl, ihr, BinaryTree.numNodes]
    push_cast
    ring

private lemma toPlane_injective : Function.Injective toPlane := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | node _ l r => simp [toPlane, leaf] at h
  | node x l r ihl ihr =>
    intro b h
    cases b with
    | nil => simp [toPlane, leaf] at h
    | node y l' r' =>
      simp only [toPlane, Cslib.Algorithms.Lean.EulerTourTree.Tree.node.injEq, List.cons.injEq,
        and_true, true_and] at h
      rw [ihl h.1, ihr h.2]

private lemma exists_toPlane {t : PlaneTree}
    (h : vertexSum (fun j => -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
      2 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0)) t = 0) : ∃ b, toPlane b = t := by
  have hg : ∀ j : ℕ, (0 : ℤ) ≤ -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
      2 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
      0 * (if j = 3 then 1 else 0) := by
    intro j; rcases j with _ | _ | j <;> simp; omega
  induction t using Cslib.Algorithms.Lean.EulerTourTree.Tree.children_ind with
  | node u cs ih =>
    obtain ⟨h1, h2⟩ := vertexSum_eq_zero hg h
    rcases cs with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact ⟨.nil, by cases u; rfl⟩
    · simp at h1
    · obtain ⟨bx, hx⟩ := ih x (by simp) (h2 x (by simp))
      obtain ⟨by', hy⟩ := ih y (by simp) (h2 y (by simp))
      exact ⟨.node () bx by', by rw [toPlane, hx, hy]⟩
    · simp at h1; omega

/-- **Minimal-branching trees are counted by a Catalan number** (Hower–Heitsch, Remark after
Proposition 3.3.1). For every odd $n$, the number of plane trees with $n$ edges and count vector
$(1, \tfrac{n+1}{2}, 0)$ is the Catalan number $C_{(n-1)/2}$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Remark after Proposition 3.3.1 and equation (2). -/
theorem ncard_trees_eq_catalan {n : ℕ} (ho : Odd n) :
    Set.ncard {t | numEdges t = n ∧ countVector t = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))} =
      catalan ((n - 1) / 2) := by
  obtain ⟨j, rfl⟩ := ho
  have hj : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hj]
  have hset : {t | numEdges t = 2 * j + 1 ∧
      countVector t = ((1 : ℝ), (((2 * j + 1 : ℕ) : ℝ) + 1) / 2, (0 : ℝ))} =
      (fun b => (.node () [toPlane b] : PlaneTree)) ''
        (BinaryTree.treesOfNumNodesEq j : Set (BinaryTree Unit)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, BinaryTree.mem_treesOfNumNodesEq]
    constructor
    · rintro ⟨ht, hc⟩
      obtain ⟨hr, h0, h1⟩ := cv_eq hc
      have hr' : rootDegree t = 1 := by exact_mod_cast hr
      have h0' : (nonRootCount 0 t : ℤ) = j + 1 := by
        have : (nonRootCount 0 t : ℝ) = j + 1 := by rw [h0]; push_cast; ring
        exact_mod_cast this
      have h1' : (nonRootCount 1 t : ℤ) = 0 := by exact_mod_cast h1
      have ht' : (numEdges t : ℤ) = 2 * j + 1 := by exact_mod_cast ht
      have hcombo := nonRootSum_combo (-2) 1 2 2 0 0 t
      obtain ⟨u, c, rfl⟩ := single_child hr'
      obtain ⟨e, -, s⟩ := single_child_stats u c
      rw [s] at hcombo
      obtain ⟨b, rfl⟩ := exists_toPlane (t := c) (by rw [hcombo]; linarith)
      refine ⟨b, ?_, by cases u; rfl⟩
      have hs := vertexSum_toPlane (fun _ => 1) b
      rw [vertexSum_one] at hs
      have : ((b.numNodes : ℕ) : ℤ) = j := by linarith
      exact_mod_cast this
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨e, r, z, o⟩ := node_single_stats (toPlane b)
      simp only [vertexSum_toPlane, hb] at e z o
      norm_num at e z o
      have z' : nonRootCount 0 (.node () [toPlane b]) = j + 1 := by omega
      have o' : nonRootCount 1 (.node () [toPlane b]) = 0 := by omega
      refine ⟨by omega, ?_⟩
      simp only [countVector, r, z', o']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> vtx
  rw [hset, Set.ncard_image_of_injective _ (fun a b h => toPlane_injective (by
    simpa [Cslib.Algorithms.Lean.EulerTourTree.Tree.node.injEq] using h)),
    Set.ncard_coe_finset, BinaryTree.treesOfNumNodesEq_card_eq_catalan]


private lemma branching_facts (t : PlaneTree) :
    (∀ k : ℕ, 2 ≤ k → ((k : ℤ) - 2) * nonRootCount k t ≤
      2 * (nonRootCount 0 t : ℤ) + nonRootCount 1 t - numEdges t - rootDegree t) ∧
    (numEdges t : ℤ) - nonRootCount 0 t - nonRootCount 1 t - nonRootCount 2 t ≤
      2 * (nonRootCount 0 t : ℤ) + nonRootCount 1 t - numEdges t - rootDegree t ∧
    0 ≤ (numEdges t : ℤ) - nonRootCount 0 t - nonRootCount 1 t - nonRootCount 2 t ∧
    2 * (nonRootCount 0 t : ℤ) + nonRootCount 1 t - numEdges t - rootDegree t ≤
      ((numEdges t : ℤ) - 3) *
        ((numEdges t : ℤ) - nonRootCount 0 t - nonRootCount 1 t - nonRootCount 2 t) ∧
    (nonRootCount 3 t : ℤ) +
        2 * ((numEdges t : ℤ) - nonRootCount 0 t - nonRootCount 1 t - nonRootCount 2 t -
          nonRootCount 3 t) ≤
      2 * (nonRootCount 0 t : ℤ) + nonRootCount 1 t - numEdges t - rootDegree t ∧
    (nonRootCount 3 t : ℤ) ≤
      (numEdges t : ℤ) - nonRootCount 0 t - nonRootCount 1 t - nonRootCount 2 t := by
  set n : ℤ := (numEdges t : ℤ) with hn
  have hV := nonRootSum_combo (-2) 1 2 1 0 0 t
  have hM := nonRootSum_combo 1 0 (-1) (-1) (-1) 0 t
  have hZ := nonRootSum_zero t
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := nonRootSum_mono (f := fun j => ((k : ℤ) - 2) * (if j = k then 1 else 0))
      (g := fun j => -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
        1 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j _; split_ifs <;> omega)
    rw [nonRootSum_mul, nonRootSum_ind, hV] at hm
    linarith
  · have hm := nonRootSum_mono (f := fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
        (-1) * (if j = 1 then 1 else 0) + (-1) * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0))
      (g := fun j => -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
        1 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j _; split_ifs <;> omega)
    rw [hM, hV] at hm
    linarith
  · have hm := nonRootSum_mono (f := fun _ => 0)
      (g := fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
        (-1) * (if j = 1 then 1 else 0) + (-1) * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j _; split_ifs <;> omega)
    rw [hM, hZ] at hm
    linarith
  · have hm := nonRootSum_mono
      (f := fun j => -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
        1 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0))
      (g := fun j => (n - 3) + 0 * (j : ℤ) + (-(n - 3)) * (if j = 0 then 1 else 0) +
        (-(n - 3)) * (if j = 1 then 1 else 0) + (-(n - 3)) * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j hj; split_ifs <;> omega)
    rw [hV, nonRootSum_combo] at hm
    linarith
  · have hm := nonRootSum_mono (f := fun j => 2 + 0 * (j : ℤ) + (-2) * (if j = 0 then 1 else 0) +
        (-2) * (if j = 1 then 1 else 0) + (-2) * (if j = 2 then 1 else 0) +
        (-1) * (if j = 3 then 1 else 0))
      (g := fun j => -2 + 1 * (j : ℤ) + 2 * (if j = 0 then 1 else 0) +
        1 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j _; split_ifs <;> omega)
    rw [nonRootSum_combo, hV] at hm
    linarith
  · have hm := nonRootSum_mono (f := fun j => 0 + 0 * (j : ℤ) + 0 * (if j = 0 then 1 else 0) +
        0 * (if j = 1 then 1 else 0) + 0 * (if j = 2 then 1 else 0) +
        1 * (if j = 3 then 1 else 0))
      (g := fun j => 1 + 0 * (j : ℤ) + (-1) * (if j = 0 then 1 else 0) +
        (-1) * (if j = 1 then 1 else 0) + (-1) * (if j = 2 then 1 else 0) +
        0 * (if j = 3 then 1 else 0)) t (by intro j _; split_ifs <;> omega)
    rw [nonRootSum_combo, hM] at hm
    linarith

/-- **Minimal branching for odd `n`** (Hower–Heitsch, Proposition 3.3.1 (i)). Let $n$ be odd and
let $T$ be a plane tree with $n$ edges and count vector $(1, \tfrac{n+1}{2}, 0)$. Then
$d_2 = \tfrac{n-1}{2}$ and $d_k = 0$ for every $k \ge 3$: every multiloop of the structure has
three helices.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.3.1 (i). -/
theorem nonRootCount_of_minimal_odd {n : ℕ} (ho : Odd n) {t : PlaneTree} (ht : numEdges t = n)
    (hc : countVector t = ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))) :
    nonRootCount 2 t = (n - 1) / 2 ∧ ∀ k, 3 ≤ k → nonRootCount k t = 0 := by
  obtain ⟨j, rfl⟩ := ho
  obtain ⟨hr, h0, h1⟩ := cv_eq hc
  have hr' : rootDegree t = 1 := by exact_mod_cast hr
  have h0' : nonRootCount 0 t = j + 1 := by
    have : (nonRootCount 0 t : ℝ) = j + 1 := by rw [h0]; push_cast; ring
    exact_mod_cast this
  have h1' : nonRootCount 1 t = 0 := by exact_mod_cast h1
  obtain ⟨f1, f2, f3, -, -, -⟩ := branching_facts t
  simp only [ht, hr', h0', h1'] at f1 f2 f3
  push_cast at f1 f2 f3
  refine ⟨by omega, fun k hk => ?_⟩
  have := f1 k (by omega)
  have hk' : (1 : ℤ) ≤ (k : ℤ) - 2 := by omega
  nlinarith

/-- **Near-minimal branching for even `n`, first two cases** (Hower–Heitsch, Proposition 3.3.1
(ii)). Let $n$ be even and let $T$ be a plane tree with $n$ edges whose count vector is
$(1, \tfrac n2, 1)$ or $(2, \tfrac{n+2}{2}, 0)$. Then $d_2 = \tfrac{n-2}{2}$ and $d_k = 0$ for
every $k \ge 3$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.3.1 (ii). -/
theorem nonRootCount_of_nearMinimal_even {n : ℕ} (he : Even n) {t : PlaneTree}
    (ht : numEdges t = n)
    (hc : countVector t = ((1 : ℝ), (n : ℝ) / 2, (1 : ℝ)) ∨
      countVector t = ((2 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) :
    nonRootCount 2 t = (n - 2) / 2 ∧ ∀ k, 3 ≤ k → nonRootCount k t = 0 := by
  obtain ⟨j, rfl⟩ := he
  obtain ⟨f1, f2, f3, -, -, -⟩ := branching_facts t
  simp only [ht] at f1 f2 f3
  rcases hc with hc | hc
  · obtain ⟨hr, h0, h1⟩ := cv_eq hc
    have hr' : rootDegree t = 1 := by exact_mod_cast hr
    have h0' : nonRootCount 0 t = j := by
      have : (nonRootCount 0 t : ℝ) = j := by rw [h0]; push_cast; ring
      exact_mod_cast this
    have h1' : nonRootCount 1 t = 1 := by exact_mod_cast h1
    simp only [hr', h0', h1'] at f1 f2 f3
    push_cast at f1 f2 f3
    refine ⟨by omega, fun k hk => ?_⟩
    have := f1 k (by omega)
    have hk' : (1 : ℤ) ≤ (k : ℤ) - 2 := by omega
    nlinarith
  · obtain ⟨hr, h0, h1⟩ := cv_eq hc
    have hr' : rootDegree t = 2 := by exact_mod_cast hr
    have h0' : nonRootCount 0 t = j + 1 := by
      have : (nonRootCount 0 t : ℝ) = j + 1 := by rw [h0]; push_cast; ring
      exact_mod_cast this
    have h1' : nonRootCount 1 t = 0 := by exact_mod_cast h1
    simp only [hr', h0', h1'] at f1 f2 f3
    push_cast at f1 f2 f3
    refine ⟨by omega, fun k hk => ?_⟩
    have := f1 k (by omega)
    have hk' : (1 : ℤ) ≤ (k : ℤ) - 2 := by omega
    nlinarith

/-- **Near-minimal branching for even `n`, one four-way loop** (Hower–Heitsch, Proposition 3.3.1
(iii)). Let $n \ge 4$ be even and let $T$ be a plane tree with $n$ edges and count vector
$(1, \tfrac{n+2}{2}, 0)$. Then $d_2 = \tfrac{n-4}{2}$, $d_3 = 1$ and $d_k = 0$ for every
$k \ge 4$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.3.1 (iii). -/
theorem nonRootCount_of_fourWay_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) {t : PlaneTree}
    (ht : numEdges t = n) (hc : countVector t = ((1 : ℝ), ((n : ℝ) + 2) / 2, (0 : ℝ))) :
    nonRootCount 2 t = (n - 4) / 2 ∧ nonRootCount 3 t = 1 ∧
      ∀ k, 4 ≤ k → nonRootCount k t = 0 := by
  obtain ⟨j, rfl⟩ := he
  obtain ⟨hr, h0, h1⟩ := cv_eq hc
  have hr' : rootDegree t = 1 := by exact_mod_cast hr
  have h0' : nonRootCount 0 t = j + 1 := by
    have : (nonRootCount 0 t : ℝ) = j + 1 := by rw [h0]; push_cast; ring
    exact_mod_cast this
  have h1' : nonRootCount 1 t = 0 := by exact_mod_cast h1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := branching_facts t
  simp only [ht, hr', h0', h1'] at f1 f2 f3 f4 f5 f6
  push_cast at f1 f2 f3 f4 f5 f6
  have hm : (j : ℤ) + j - (j + 1) - 0 - (nonRootCount 2 t : ℤ) = 1 := by nlinarith
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have := f1 k (by omega)
  have hk' : (2 : ℤ) ≤ (k : ℤ) - 2 := by omega
  nlinarith


/-! ### Lattice points -/

/-- **Lattice point.** The point $(r, d_0, d_1) \in \mathbb{R}^3$ of an integer triple
$(r, d_0, d_1) \in \mathbb{Z}^3$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2. -/
noncomputable def latticePoint (z : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((z.1 : ℝ), (z.2.1 : ℝ), (z.2.2 : ℝ))

/-- **Open triangle.** For $p, q, s \in \mathbb{R}^3$, the set of combinations
$a p + b q + c s$ with $a, b, c > 0$ and $a + b + c = 1$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2. -/
def openTriangle (p q s : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ x = a • p + b • q + c • s}

private lemma tetra_slacks {n : ℝ} {x : ℝ × ℝ × ℝ} {p q r s : ℝ} (hsum : p + q + r + s = 1)
    (hx : x = p • ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) + q • ((1 : ℝ), n - 1, (0 : ℝ)) +
      r • ((1 : ℝ), (1 : ℝ), n - 1) + s • (n, n, (0 : ℝ))) :
    x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 - (2 * n - n ^ 2) = p * ((n - 1) * (n - 3) / 2) ∧
    -x.1 + 2 * x.2.1 + x.2.2 - n = q * (n - 3) ∧ x.2.2 = r * (n - 1) ∧
    x.1 - 1 = s * (n - 1) := by
  subst hx
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨by linear_combination (2 * n - n ^ 2) * hsum, by linear_combination n * hsum,
    by ring, by linear_combination hsum⟩

private lemma tetra_decomp {n : ℝ} (hn : 4 ≤ n) (x : ℝ × ℝ × ℝ) :
    ∃ p q r s : ℝ, p + q + r + s = 1 ∧
      x = p • ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) + q • ((1 : ℝ), n - 1, (0 : ℝ)) +
        r • ((1 : ℝ), (1 : ℝ), n - 1) + s • (n, n, (0 : ℝ)) := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn3 : n - 3 ≠ 0 := by linarith
  refine ⟨(x₁ + (1 - n) * x₂ + (2 - n) * x₃ - (2 * n - n ^ 2)) / ((n - 1) * (n - 3) / 2),
    (-x₁ + 2 * x₂ + x₃ - n) / (n - 3), x₃ / (n - 1), (x₁ - 1) / (n - 1), ?_, ?_⟩
  · field_simp
    ring
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring



private lemma pos_of_mul {a K : ℝ} (hK : 0 < K) (h : 0 < a * K) : 0 < a := by
  by_contra h'; push Not at h'; nlinarith

private lemma openTriangle_aDE {n : ℝ} (hn : 4 ≤ n) (x : ℝ × ℝ × ℝ) :
    x ∈ openTriangle ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) ((1 : ℝ), n - 1, (0 : ℝ))
      ((1 : ℝ), (1 : ℝ), n - 1) ↔
    x.1 = 1 ∧ 0 < x.2.2 ∧ n < -x.1 + 2 * x.2.1 + x.2.2 ∧
      2 * n - n ^ 2 < x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 := by
  have hK : 0 < (n - 1) * (n - 3) / 2 := by nlinarith
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks (n := n) (x := x)
      (p := α) (q := β) (r := γ) (s := 0) (by linarith)
      (by rw [hx, zero_smul, add_zero])
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    obtain ⟨p, q, r, s, hs, hx⟩ := tetra_decomp hn x
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks hs hx
    have hs0 : s = 0 := by
      have : s * (n - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exfalso; linarith
    rw [hs0, zero_smul, add_zero] at hx
    exact ⟨p, q, r, pos_of_mul hK (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 3)
      (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 1) (by linarith), by linarith, hx⟩

private lemma openTriangle_aDF {n : ℝ} (hn : 4 ≤ n) (x : ℝ × ℝ × ℝ) :
    x ∈ openTriangle ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) ((1 : ℝ), n - 1, (0 : ℝ)) (n, n, (0 : ℝ)) ↔
    x.2.2 = 0 ∧ 1 < x.1 ∧ n < -x.1 + 2 * x.2.1 + x.2.2 ∧
      2 * n - n ^ 2 < x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 := by
  have hK : 0 < (n - 1) * (n - 3) / 2 := by nlinarith
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks (n := n) (x := x)
      (r := 0) (p := α) (q := β) (s := γ) (by linarith)
      (by rw [hx, zero_smul, add_zero])
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    obtain ⟨p, q, r, s, hs, hx⟩ := tetra_decomp hn x
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks hs hx
    have hr0 : r = 0 := by
      have : r * (n - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exfalso; linarith
    rw [hr0, zero_smul, add_zero] at hx
    exact ⟨p, q, s, pos_of_mul hK (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 3)
      (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 1) (by linarith), by linarith, hx⟩

private lemma openTriangle_aEF {n : ℝ} (hn : 4 ≤ n) (x : ℝ × ℝ × ℝ) :
    x ∈ openTriangle ((1 : ℝ), (n + 1) / 2, (0 : ℝ)) ((1 : ℝ), (1 : ℝ), n - 1)
      (n, n, (0 : ℝ)) ↔
    -x.1 + 2 * x.2.1 + x.2.2 = n ∧ 1 < x.1 ∧ 0 < x.2.2 ∧
      2 * n - n ^ 2 < x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 := by
  have hK : 0 < (n - 1) * (n - 3) / 2 := by nlinarith
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks (n := n) (x := x)
      (q := 0) (p := α) (r := β) (s := γ) (by linarith)
      (by rw [hx, zero_smul, add_zero])
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    obtain ⟨p, q, r, s, hs, hx⟩ := tetra_decomp hn x
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks hs hx
    have hq0 : q = 0 := by
      have : q * (n - 3) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exfalso; linarith
    rw [hq0, zero_smul, add_zero] at hx
    exact ⟨p, r, s, pos_of_mul hK (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 1)
      (by linarith), pos_of_mul (by linarith : (0 : ℝ) < n - 1) (by linarith), by linarith, hx⟩

private lemma openTriangle_DEF {n : ℝ} (hn : 4 ≤ n) (x : ℝ × ℝ × ℝ) :
    x ∈ openTriangle ((1 : ℝ), (1 : ℝ), n - 1) ((1 : ℝ), n - 1, (0 : ℝ)) (n, n, (0 : ℝ)) ↔
    x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 = 2 * n - n ^ 2 ∧ 1 < x.1 ∧ 0 < x.2.2 ∧
      n < -x.1 + 2 * x.2.1 + x.2.2 := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, hx⟩
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks (n := n) (x := x)
      (p := 0) (q := β) (r := α) (s := γ) (by linarith)
      (by rw [hx, zero_smul, zero_add]; abel)
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨k1, k2, k3, k4⟩
    obtain ⟨p, q, r, s, hs, hx⟩ := tetra_decomp hn x
    obtain ⟨h1, h2, h3, h4⟩ := tetra_slacks hs hx
    have hK : (n - 1) * (n - 3) / 2 ≠ 0 := by
      have : 0 < (n - 1) * (n - 3) / 2 := by nlinarith
      linarith
    have hp0 : p = 0 := by
      have : p * ((n - 1) * (n - 3) / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hK
    rw [hp0, zero_smul, zero_add] at hx
    refine ⟨r, q, s, pos_of_mul (by linarith : (0 : ℝ) < n - 1) (by linarith),
      pos_of_mul (by linarith : (0 : ℝ) < n - 3) (by linarith),
      pos_of_mul (by linarith : (0 : ℝ) < n - 1) (by linarith), by linarith, ?_⟩
    rw [hx]; abel

/-- **No interior lattice points on the facet opposite the minimal-branching vertex**
(Hower–Heitsch, Proposition 3.2.1). For every $n \ge 5$, no integer point lies in the open
triangle with vertices $(1, 1, n-1)$, $(1, n-1, 0)$ and $(n, n, 0)$.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Proposition 3.2.1. -/
theorem lattice_openTriangle_DEF_eq_empty {n : ℕ} (hn : 5 ≤ n) :
    {z : ℤ × ℤ × ℤ | latticePoint z ∈ openTriangle ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) ((n : ℝ), (n : ℝ), (0 : ℝ))} = ∅ := by
  ext ⟨r, d₀, d₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k1, k2, k3, k4⟩ := (openTriangle_DEF (by linarith) _).mp h
  simp only [latticePoint] at k1 k2 k3 k4
  have e1 : r + (1 - (n : ℤ)) * d₀ + (2 - n) * d₁ = 2 * n - n ^ 2 := by exact_mod_cast k1
  have e2 : 1 < r := by exact_mod_cast k2
  have e3 : 0 < d₁ := by exact_mod_cast k3
  have e4 : (n : ℤ) < -r + 2 * d₀ + d₁ := by exact_mod_cast k4
  have hn2 : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ (n : ℤ) - d₀ - d₁ := by nlinarith
  nlinarith



private lemma card_odd_rows (K : ℕ) :
    ((Finset.range K).sigma fun c => Finset.range (2 * c + 1)).card = K ^ 2 := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

private lemma card_even_rows (K : ℕ) :
    ((Finset.range K).sigma fun c => Finset.range (2 * c)).card = K * (K - 1) := by
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    cases K with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma ncard_image_rows {S : Set (ℤ × ℤ × ℤ)} {s : Finset (Σ _ : ℕ, ℕ)}
    (ψ : (Σ _ : ℕ, ℕ) → ℤ × ℤ × ℤ)
    (hinj : ∀ c t c' t' : ℕ, (⟨c, t⟩ : Σ _ : ℕ, ℕ) ∈ s → (⟨c', t'⟩ : Σ _ : ℕ, ℕ) ∈ s →
      ψ ⟨c, t⟩ = ψ ⟨c', t'⟩ → c = c' ∧ t = t')
    (hS : S = ψ '' ↑s) : S.ncard = s.card ∧ S.Finite := by
  refine ⟨?_, hS ▸ (s.finite_toSet.image ψ)⟩
  rw [hS, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  rintro ⟨c, t⟩ h ⟨c', t'⟩ h' e
  obtain ⟨rfl, rfl⟩ := hinj c t c' t' h h' e
  rfl

private lemma sq_div_four (k : ℕ) (hk : 2 ≤ k) : (2 * k + 1 - 3) ^ 2 / 4 = (k - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show 2 * (m + 2) + 1 - 3 = 2 * (m + 1) by omega, show m + 2 - 1 = m + 1 by omega,
    mul_pow, show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma count_aDE (k : ℕ) :
    {z : ℤ × ℤ × ℤ | z.1 = 1 ∧ 1 ≤ z.2.2 ∧ 2 * (k : ℤ) + 3 ≤ 2 * z.2.1 + z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k}.ncard = (k - 1) ^ 2 := by
  rw [(ncard_image_rows (s := (Finset.range (k - 1)).sigma fun c => Finset.range (2 * c + 1))
    (fun p => ((1 : ℤ), (k : ℤ) - 1 - p.1 + 1 + p.2 + 1,
      2 * (k : ℤ) - ((k : ℤ) - 1 - p.1 + 1 + p.2) - ((k : ℤ) - 1 - p.1)))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) ?_).1, card_odd_rows]
  ext ⟨r, d₀, d₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
    Finset.mem_range, Sigma.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ (k : ℤ) - 1 - (2 * k + 1 - d₀ - d₁) by omega)
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ d₀ - 1 - (2 * k + 1 - d₀ - d₁) - 1 by omega)
    exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
    omega

private lemma count_aDF (k : ℕ) :
    {z : ℤ × ℤ × ℤ | z.2.2 = 0 ∧ 2 ≤ z.1 ∧ 2 * (k : ℤ) + 2 ≤ 2 * z.2.1 - z.1 ∧
      z.2.1 ≤ 2 * k}.ncard = (k - 1) ^ 2 := by
  rw [(ncard_image_rows (s := (Finset.range (k - 1)).sigma fun c => Finset.range (2 * c + 1))
    (fun p => (2 * (k : ℤ) + 1 - ((k : ℤ) - 1 - p.1) - ((k : ℤ) - 1 - p.1 + 1 + p.2),
      2 * (k : ℤ) + 1 - ((k : ℤ) - 1 - p.1), (0 : ℤ)))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) ?_).1, card_odd_rows]
  ext ⟨r, d₀, d₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
    Finset.mem_range, Sigma.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ (k : ℤ) - 1 - (2 * k + 1 - d₀) by omega)
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ d₀ - r - (2 * k + 1 - d₀) - 1 by omega)
    exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
    omega

private lemma count_aEF (k : ℕ) :
    {z : ℤ × ℤ × ℤ | -z.1 + 2 * z.2.1 + z.2.2 = 2 * (k : ℤ) + 1 ∧ 2 ≤ z.1 ∧ 1 ≤ z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k}.ncard = (k - 1) ^ 2 := by
  rw [(ncard_image_rows (s := (Finset.range (k - 1)).sigma fun c => Finset.range (2 * c + 1))
    (fun p => (2 + (p.2 : ℤ), 2 + (p.2 : ℤ) + ((k : ℤ) - 1 - p.1),
      2 * (k : ℤ) + 1 - (2 + p.2) - 2 * ((k : ℤ) - 1 - p.1)))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) ?_).1, card_odd_rows]
  ext ⟨r, d₀, d₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
    Finset.mem_range, Sigma.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ (k : ℤ) - 1 - (2 * k + 1 - d₀ - d₁) by omega)
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r - 2 by omega)
    exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
    omega

/-- **Interior lattice points of three facets for odd `n`** (Hower–Heitsch, Section 3.2). For
every odd $n \ge 5$, each of the open triangles with vertex sets
$\{(1, \tfrac{n+1}{2}, 0), (1, n-1, 0), (1, 1, n-1)\}$,
$\{(1, \tfrac{n+1}{2}, 0), (1, n-1, 0), (n, n, 0)\}$ and
$\{(1, \tfrac{n+1}{2}, 0), (1, 1, n-1), (n, n, 0)\}$ contains exactly $\tfrac14 (n-3)^2$ integer
points.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2 (sentence after Proposition 3.2.1). -/
theorem ncard_lattice_openTriangle_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    {z : ℤ × ℤ × ℤ | latticePoint z ∈ openTriangle ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1)}.ncard =
        (n - 3) ^ 2 / 4 ∧
    {z : ℤ × ℤ × ℤ | latticePoint z ∈ openTriangle ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))
      ((1 : ℝ), (n : ℝ) - 1, (0 : ℝ)) ((n : ℝ), (n : ℝ), (0 : ℝ))}.ncard = (n - 3) ^ 2 / 4 ∧
    {z : ℤ × ℤ × ℤ | latticePoint z ∈ openTriangle ((1 : ℝ), ((n : ℝ) + 1) / 2, (0 : ℝ))
      ((1 : ℝ), (1 : ℝ), (n : ℝ) - 1) ((n : ℝ), (n : ℝ), (0 : ℝ))}.ncard =
        (n - 3) ^ 2 / 4 := by
  obtain ⟨k, rfl⟩ := ho
  have hk : 2 ≤ k := by omega
  rw [sq_div_four k hk]
  have hn' : (4 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    have : (5 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩
  · rw [← count_aDE k]
    congr 1
    ext ⟨r, d₀, d₁⟩
    rw [Set.mem_ofPred_eq, openTriangle_aDE hn']
    simp only [latticePoint, Set.mem_ofPred_eq]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have e1 : r = 1 := by exact_mod_cast h1
      have e2 : 0 < d₁ := by exact_mod_cast h2
      have e3 : 2 * (k : ℤ) + 1 < -r + 2 * d₀ + d₁ := by exact_mod_cast h3
      have e4 : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by exact_mod_cast h4
      refine ⟨e1, by omega, by omega, ?_⟩
      by_contra hc
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k - 2 by omega)
        (show (0 : ℤ) ≤ -(2 * k + 1 - d₀ - d₁) by omega)]
    · rintro ⟨h1, h2, h3, h4⟩
      have hm : (0 : ℤ) ≤ (2 * k + 1 - d₀ - d₁) - 1 := by omega
      refine ⟨by exact_mod_cast h1, by exact_mod_cast (show (0 : ℤ) < d₁ by omega),
        by exact_mod_cast (show 2 * (k : ℤ) + 1 < -r + 2 * d₀ + d₁ by omega), ?_⟩
      have : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k by omega) hm]
      exact_mod_cast this
  · rw [← count_aDF k]
    congr 1
    ext ⟨r, d₀, d₁⟩
    rw [Set.mem_ofPred_eq, openTriangle_aDF hn']
    simp only [latticePoint, Set.mem_ofPred_eq]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have e1 : d₁ = 0 := by exact_mod_cast h1
      have e2 : 1 < r := by exact_mod_cast h2
      have e3 : 2 * (k : ℤ) + 1 < -r + 2 * d₀ + d₁ := by exact_mod_cast h3
      have e4 : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by exact_mod_cast h4
      refine ⟨e1, by omega, by omega, ?_⟩
      by_contra hc
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k - 2 by omega)
        (show (0 : ℤ) ≤ -(2 * k + 1 - d₀ - d₁) by omega)]
    · rintro ⟨h1, h2, h3, h4⟩
      have hm : (0 : ℤ) ≤ (2 * k + 1 - d₀ - d₁) - 1 := by omega
      refine ⟨by exact_mod_cast h1, by exact_mod_cast (show (1 : ℤ) < r by omega),
        by exact_mod_cast (show 2 * (k : ℤ) + 1 < -r + 2 * d₀ + d₁ by omega), ?_⟩
      have : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k by omega) hm]
      exact_mod_cast this
  · rw [← count_aEF k]
    congr 1
    ext ⟨r, d₀, d₁⟩
    rw [Set.mem_ofPred_eq, openTriangle_aEF hn']
    simp only [latticePoint, Set.mem_ofPred_eq]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have e1 : -r + 2 * d₀ + d₁ = 2 * (k : ℤ) + 1 := by exact_mod_cast h1
      have e2 : 1 < r := by exact_mod_cast h2
      have e3 : 0 < d₁ := by exact_mod_cast h3
      have e4 : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by exact_mod_cast h4
      refine ⟨e1, by omega, by omega, ?_⟩
      by_contra hc
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k - 2 by omega)
        (show (0 : ℤ) ≤ -(2 * k + 1 - d₀ - d₁) by omega)]
    · rintro ⟨h1, h2, h3, h4⟩
      have hm : (0 : ℤ) ≤ (2 * k + 1 - d₀ - d₁) - 1 := by omega
      refine ⟨by exact_mod_cast h1, by exact_mod_cast (show (1 : ℤ) < r by omega),
        by exact_mod_cast (show (0 : ℤ) < d₁ by omega), ?_⟩
      have : 2 * (2 * (k : ℤ) + 1) - (2 * k + 1) ^ 2 <
          r + (1 - (2 * k + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k by omega) hm]
      exact_mod_cast this


private lemma count_A (k : ℕ) :
    {z : ℤ × ℤ × ℤ | z.1 = 1 ∧ 0 ≤ z.2.2 ∧ 2 * (k : ℤ) + 2 ≤ 2 * z.2.1 + z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k}.ncard = k ^ 2 ∧
    {z : ℤ × ℤ × ℤ | z.1 = 1 ∧ 0 ≤ z.2.2 ∧ 2 * (k : ℤ) + 2 ≤ 2 * z.2.1 + z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k}.Finite := by
  have h := ncard_image_rows (s := (Finset.range k).sigma fun c => Finset.range (2 * c + 1))
    (S := {z : ℤ × ℤ × ℤ | z.1 = 1 ∧ 0 ≤ z.2.2 ∧ 2 * (k : ℤ) + 2 ≤ 2 * z.2.1 + z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k})
    (fun p => ((1 : ℤ), (k : ℤ) - p.1 + p.2 + 1, 2 * (p.1 : ℤ) - p.2))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) (by
      ext ⟨r, d₀, d₁⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_range, Sigma.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d₀ + d₁ - k - 1 by omega)
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
          (show 0 ≤ 2 * (d₀ + d₁ - k - 1) - d₁ by omega)
        exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
      · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
        omega)
  rw [card_odd_rows] at h
  exact h

private lemma count_B (k : ℕ) :
    {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ z.2.2 = 0 ∧ 2 * (k : ℤ) + 1 ≤ 2 * z.2.1 - z.1 ∧
      z.2.1 ≤ 2 * k}.ncard = k * (k - 1) ∧
    {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ z.2.2 = 0 ∧ 2 * (k : ℤ) + 1 ≤ 2 * z.2.1 - z.1 ∧
      z.2.1 ≤ 2 * k}.Finite := by
  have h := ncard_image_rows (s := (Finset.range k).sigma fun c => Finset.range (2 * c))
    (S := {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ z.2.2 = 0 ∧ 2 * (k : ℤ) + 1 ≤ 2 * z.2.1 - z.1 ∧
      z.2.1 ≤ 2 * k})
    (fun p => (2 * (p.1 : ℤ) + 1 - p.2, (k : ℤ) + p.1 + 1, (0 : ℤ)))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) (by
      ext ⟨r, d₀, d₁⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_range, Sigma.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d₀ - k - 1 by omega)
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
          (show 0 ≤ 2 * (d₀ - k - 1) + 1 - r by omega)
        exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
      · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
        omega)
  rw [card_even_rows] at h
  exact h

private lemma count_C (k : ℕ) :
    {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ 1 ≤ z.2.2 ∧ -z.1 + 2 * z.2.1 + z.2.2 = 2 * (k : ℤ) + 1 ∧
      z.2.1 + z.2.2 ≤ 2 * k + 1}.ncard = k ^ 2 ∧
    {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ 1 ≤ z.2.2 ∧ -z.1 + 2 * z.2.1 + z.2.2 = 2 * (k : ℤ) + 1 ∧
      z.2.1 + z.2.2 ≤ 2 * k + 1}.Finite := by
  have h := ncard_image_rows (s := (Finset.range k).sigma fun c => Finset.range (2 * c + 1))
    (S := {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ 1 ≤ z.2.2 ∧ -z.1 + 2 * z.2.1 + z.2.2 = 2 * (k : ℤ) + 1 ∧
      z.2.1 + z.2.2 ≤ 2 * k + 1})
    (fun p => (2 + (p.2 : ℤ), (k : ℤ) + 1 + p.2 - p.1, 2 * (p.1 : ℤ) + 1 - p.2))
    (by
      intro c t c' t' h h' e
      simp only [Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq] at h h' e
      omega) (by
      ext ⟨r, d₀, d₁⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_range, Sigma.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d₀ + d₁ - k - 2 by omega)
        obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r - 2 by omega)
        exact ⟨c, t, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
      · rintro ⟨c, t, ⟨hc, ht⟩, h1, h2, h3⟩
        omega)
  rw [card_odd_rows] at h
  exact h

private lemma lt_of_mem_interior {P : Set (ℝ × ℝ × ℝ)} {x ρ : ℝ × ℝ × ℝ} {b : ℝ}
    (hρ : ρ ≠ 0) (hP : ∀ y ∈ P, b ≤ dot ρ y) (hx : x ∈ interior P) : b < dot ρ x := by
  have hT : Filter.Tendsto (fun ε : ℝ => x - ε • ρ) (nhds 0) (nhds x) := by
    have hc : Continuous (fun ε : ℝ => x - ε • ρ) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x - ε • ρ ∈ interior P ∧
      ε ∈ Set.Ioi 0 :=
    ((hT.eventually (isOpen_interior.mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨ε, hmem, hε⟩ := hev.exists
  have h1 := hP _ (interior_subset hmem)
  have hpos : 0 < dot ρ ρ := by
    obtain ⟨a, b, c⟩ := ρ
    simp only [dot]
    by_contra h
    apply hρ
    have sa := mul_self_nonneg a
    have sb := mul_self_nonneg b
    have sc := mul_self_nonneg c
    have ha : a * a = 0 := by linarith
    have hb : b * b = 0 := by linarith
    have hc : c * c = 0 := by linarith
    simp [mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc]
  have hshift : dot ρ (x - ε • ρ) = dot ρ x - ε * dot ρ ρ := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hε' : (0 : ℝ) < ε := hε
  nlinarith

private lemma frontier_iff_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (x : ℝ × ℝ × ℝ) :
    x ∈ frontier (rnaPolytope n) ↔ x ∈ branchingInequalities n ∧
      ¬ ((n : ℝ) < -x.1 + 2 * x.2.1 + x.2.2 ∧ 1 < x.1 ∧
        2 * (n : ℝ) - n ^ 2 < x.1 + (1 - n) * x.2.1 + (2 - n) * x.2.2 ∧ 0 < x.2.2) := by
  obtain ⟨hV, hH⟩ := odd_chain hn ho
  have hcl : IsClosed (rnaPolytope n) := by
    rw [hV]
    exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)).isClosed
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  have hP : ∀ y ∈ rnaPolytope n, (n : ℝ) ≤ dot (-1, 2, 1) y ∧ 1 ≤ dot (1, 0, 0) y ∧
      2 * (n : ℝ) - n ^ 2 ≤ dot (1, 1 - n, 2 - n) y ∧ 0 ≤ dot (0, 0, 1) y := by
    intro y hy
    rw [hH] at hy
    obtain ⟨k1, k2, k3, k4, -⟩ := hy
    simp only [dot]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [frontier, hcl.closure_eq, Set.mem_sdiff, hH]
  constructor
  · rintro ⟨hx, hint⟩
    refine ⟨hx, fun ⟨s1, s2, s3, s4⟩ => hint ?_⟩
    have hopen : IsOpen {y : ℝ × ℝ × ℝ | (n : ℝ) < -y.1 + 2 * y.2.1 + y.2.2 ∧ 1 < y.1 ∧
        2 * (n : ℝ) - n ^ 2 < y.1 + (1 - n) * y.2.1 + (2 - n) * y.2.2 ∧ 0 < y.2.2} := by
      have c1 : Continuous fun y : ℝ × ℝ × ℝ => -y.1 + 2 * y.2.1 + y.2.2 := by fun_prop
      have c2 : Continuous fun y : ℝ × ℝ × ℝ => y.1 := by fun_prop
      have c3 : Continuous fun y : ℝ × ℝ × ℝ =>
          y.1 + (1 - (n : ℝ)) * y.2.1 + (2 - (n : ℝ)) * y.2.2 := by fun_prop
      have c4 : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := by fun_prop
      exact (isOpen_lt continuous_const c1).inter ((isOpen_lt continuous_const c2).inter
        ((isOpen_lt continuous_const c3).inter (isOpen_lt continuous_const c4)))
    refine interior_maximal ?_ hopen ⟨s1, s2, s3, s4⟩
    rintro y ⟨t1, t2, t3, t4⟩
    exact ⟨t1.le, t2.le, t3.le, t4.le, fun he => absurd he hne⟩
  · rintro ⟨hx, hns⟩
    refine ⟨hx, fun hint => hns ?_⟩
    rw [← hH] at hint
    have l1 := lt_of_mem_interior (ρ := (-1, 2, 1)) (by simp) (fun y hy => (hP y hy).1) hint
    have l2 := lt_of_mem_interior (ρ := (1, 0, 0)) (by simp) (fun y hy => (hP y hy).2.1) hint
    have l3 := lt_of_mem_interior (ρ := (1, 1 - n, 2 - n)) (by simp)
      (fun y hy => (hP y hy).2.2.1) hint
    have l4 := lt_of_mem_interior (ρ := (0, 0, 1)) (by simp) (fun y hy => (hP y hy).2.2.2) hint
    simp only [dot] at l1 l2 l3 l4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩


private lemma frontier_int {n : ℕ} (ho : Odd n) (r d₀ d₁ : ℤ) :
    (latticePoint (r, d₀, d₁) ∈ branchingInequalities n ∧
      ¬ ((n : ℝ) < -(latticePoint (r, d₀, d₁)).1 + 2 * (latticePoint (r, d₀, d₁)).2.1 +
          (latticePoint (r, d₀, d₁)).2.2 ∧ 1 < (latticePoint (r, d₀, d₁)).1 ∧
        2 * (n : ℝ) - n ^ 2 < (latticePoint (r, d₀, d₁)).1 +
          (1 - n) * (latticePoint (r, d₀, d₁)).2.1 + (2 - n) * (latticePoint (r, d₀, d₁)).2.2 ∧
        0 < (latticePoint (r, d₀, d₁)).2.2)) ↔
    ((n : ℤ) ≤ -r + 2 * d₀ + d₁ ∧ 1 ≤ r ∧ 2 * (n : ℤ) - n ^ 2 ≤ r + (1 - n) * d₀ + (2 - n) * d₁ ∧
      0 ≤ d₁) ∧
    ¬ ((n : ℤ) < -r + 2 * d₀ + d₁ ∧ 1 < r ∧
      2 * (n : ℤ) - n ^ 2 < r + (1 - n) * d₀ + (2 - n) * d₁ ∧ 0 < d₁) := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ho
  simp only [branchingInequalities, latticePoint, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k1, k2, k3, k4, -⟩, hns⟩
    refine ⟨⟨by exact_mod_cast k1, by exact_mod_cast k2, by exact_mod_cast k3,
      by exact_mod_cast k4⟩, fun ⟨a, b, c, d⟩ => hns ⟨by exact_mod_cast a, by exact_mod_cast b,
      by exact_mod_cast c, by exact_mod_cast d⟩⟩
  · rintro ⟨⟨k1, k2, k3, k4⟩, hns⟩
    refine ⟨⟨by exact_mod_cast k1, by exact_mod_cast k2, by exact_mod_cast k3,
      by exact_mod_cast k4, fun he => absurd he hne⟩, fun ⟨a, b, c, d⟩ =>
      hns ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c,
        by exact_mod_cast d⟩⟩

/-- **Lattice points on the boundary** (Hower–Heitsch, Section 3.2). For every odd $n \ge 5$,
the boundary of $P_n$ in $\mathbb{R}^3$ contains exactly $\tfrac14 (3n^2 - 8n + 13)$ integer
points.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2 (sentence after Proposition 3.2.1). -/
theorem ncard_lattice_frontier_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    {z : ℤ × ℤ × ℤ | latticePoint z ∈ frontier (rnaPolytope n)}.ncard =
      (3 * n ^ 2 - 8 * n + 13) / 4 := by
  have hfr := frontier_iff_of_odd hn ho
  have hint := frontier_int (n := n) ho
  obtain ⟨k, rfl⟩ := ho
  have hk : 2 ≤ k := by omega
  obtain ⟨cA, fA⟩ := count_A k
  obtain ⟨cB, fB⟩ := count_B k
  obtain ⟨cC, fC⟩ := count_C k
  set A := {z : ℤ × ℤ × ℤ | z.1 = 1 ∧ 0 ≤ z.2.2 ∧ 2 * (k : ℤ) + 2 ≤ 2 * z.2.1 + z.2.2 ∧
      z.2.1 + z.2.2 ≤ 2 * k} with hA
  set B := {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ z.2.2 = 0 ∧ 2 * (k : ℤ) + 1 ≤ 2 * z.2.1 - z.1 ∧
      z.2.1 ≤ 2 * k} with hB
  set Cs := {z : ℤ × ℤ × ℤ | 2 ≤ z.1 ∧ 1 ≤ z.2.2 ∧ -z.1 + 2 * z.2.1 + z.2.2 = 2 * (k : ℤ) + 1 ∧
      z.2.1 + z.2.2 ≤ 2 * k + 1} with hC
  have hset : {z : ℤ × ℤ × ℤ | latticePoint z ∈ frontier (rnaPolytope (2 * k + 1))} =
      insert ((1 : ℤ), (1 : ℤ), 2 * (k : ℤ))
        (insert (2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1, (0 : ℤ)) (A ∪ B ∪ Cs)) := by
    ext ⟨r, d₀, d₁⟩
    rw [Set.mem_ofPred_eq, hfr, hint]
    simp only [hA, hB, hC, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    push_cast
    have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk
    constructor
    · rintro ⟨⟨e1, e2, e3, e4⟩, hns⟩
      have hm : 0 ≤ 2 * (k : ℤ) + 1 - d₀ - d₁ := by
        by_contra h
        push Not at h
        nlinarith [mul_pos (show (0 : ℤ) < 2 * k - 2 by omega)
          (show (0 : ℤ) < -(2 * k + 1 - d₀ - d₁) by omega)]
      by_cases hr : r = 1
      · subst hr
        by_cases hm0 : 2 * (k : ℤ) + 1 - d₀ - d₁ = 0
        · have hd : d₁ = 2 * k + 1 - d₀ := by omega
          subst hd
          have : d₀ ≤ 1 := by nlinarith
          left; exact ⟨rfl, by omega, by omega⟩
        · right; right; left; left; exact ⟨rfl, e4, by omega, by omega⟩
      · by_cases hd1 : d₁ = 0
        · subst hd1
          by_cases hm0 : 2 * (k : ℤ) + 1 - d₀ = 0
          · have hd : d₀ = 2 * k + 1 := by omega
            subst hd
            have : 2 * (k : ℤ) + 1 ≤ r := by nlinarith
            right; left; exact ⟨by omega, rfl, rfl⟩
          · right; right; left; right; exact ⟨by omega, rfl, by omega, by omega⟩
        · by_cases hf : -r + 2 * d₀ + d₁ = 2 * k + 1
          · right; right; right; exact ⟨by omega, by omega, hf, by omega⟩
          · exfalso
            have hbig : r + (1 - (2 * (k : ℤ) + 1)) * d₀ + (2 - (2 * k + 1)) * d₁ =
                2 * (2 * k + 1) - (2 * k + 1) ^ 2 := by
              by_contra hb
              exact hns ⟨by omega, by omega, lt_of_le_of_ne e3 (Ne.symm hb), by omega⟩
            have hid : (2 * (k : ℤ) - 1) * (2 * k + 1 - d₀ - d₁) = d₀ - r := by
              linear_combination hbig
            by_cases hm0 : 2 * (k : ℤ) + 1 - d₀ - d₁ = 0
            · rw [hm0, mul_zero] at hid
              omega
            · have hge := mul_le_mul_of_nonneg_left
                (show (1 : ℤ) ≤ 2 * k + 1 - d₀ - d₁ by omega) (show (0 : ℤ) ≤ 2 * k - 1 by omega)
              have hr2 : 2 ≤ r := by omega
              have hd2 : 1 ≤ d₁ := by omega
              have hm1 : 1 ≤ 2 * (k : ℤ) + 1 - d₀ - d₁ := by omega
              linarith
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) |
        ⟨h1, h2, h3, h4⟩))
      · refine ⟨⟨by omega, le_rfl, by nlinarith, by omega⟩, fun ⟨_, h, _, _⟩ => by omega⟩
      · refine ⟨⟨by omega, by omega, by nlinarith, le_rfl⟩, fun ⟨_, _, _, h⟩ => by omega⟩
      · subst h1
        have hm : (0 : ℤ) ≤ (2 * k + 1 - d₀ - d₁) - 1 := by omega
        refine ⟨⟨by omega, le_rfl, by nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k by omega) hm],
          h2⟩, fun ⟨_, h, _, _⟩ => by omega⟩
      · subst h2
        have hm : (0 : ℤ) ≤ (2 * k + 1 - d₀) - 1 := by omega
        refine ⟨⟨by omega, by omega, by nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k by omega) hm],
          le_rfl⟩, fun ⟨_, _, _, h⟩ => by omega⟩
      · have hm : (0 : ℤ) ≤ 2 * k + 1 - d₀ - d₁ := by omega
        refine ⟨⟨by omega, by omega,
          by nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * k - 2 by omega) hm], by omega⟩,
          fun ⟨h, _, _, _⟩ => by omega⟩
  rw [hset]
  have hdAB : Disjoint A B := Set.disjoint_left.mpr (fun z h1 h2 => by
    simp only [hA, hB, Set.mem_ofPred_eq] at h1 h2; omega)
  have hdABC : Disjoint (A ∪ B) Cs := Set.disjoint_left.mpr (fun z h1 h2 => by
    simp only [hA, hB, hC, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
  have hF : (2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1, (0 : ℤ)) ∉ A ∪ B ∪ Cs := by
    simp only [hA, hB, hC, Set.mem_union, Set.mem_ofPred_eq]; omega
  have hE : ((1 : ℤ), (1 : ℤ), 2 * (k : ℤ)) ∉
      insert (2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1, (0 : ℤ)) (A ∪ B ∪ Cs) := by
    simp only [hA, hB, hC, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
      Prod.mk.injEq]; omega
  have hfin : (A ∪ B ∪ Cs).Finite := (fA.union fB).union fC
  rw [Set.ncard_insert_of_notMem hE (hfin.insert _), Set.ncard_insert_of_notMem hF hfin,
    Set.ncard_union_eq hdABC (fA.union fB) fC, Set.ncard_union_eq hdAB fA fB, cA, cB, cC]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  have h8 : 8 * (2 * (m + 2) + 1) ≤ 3 * (2 * (m + 2) + 1) ^ 2 := by nlinarith
  rw [show 3 * (2 * (m + 2) + 1) ^ 2 - 8 * (2 * (m + 2) + 1) + 13 =
      4 * ((m + 2) ^ 2 + (m + 2) * (m + 1) + (m + 2) ^ 2 + 1 + 1) by
    zify [h8]; ring, Nat.mul_div_cancel_left _ (by norm_num)]

/-- **Every lattice point of the RNA polytope is a count vector** (Hower–Heitsch, Section 3.2).
For every $n \ge 5$ and every integer point $z$ of $P_n$, some plane tree with $n$ edges has
count vector $z$. In particular every lattice point of $\partial P_n$ is realized by a plane tree.

Source: V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009),
Section 3.2 (sentence after Proposition 3.2.1). -/
theorem exists_tree_of_lattice {n : ℕ} (hn : 5 ≤ n) {z : ℤ × ℤ × ℤ}
    (hz : latticePoint z ∈ rnaPolytope n) :
    ∃ t, numEdges t = n ∧ countVector t = latticePoint z := by
  rw [rnaPolytope_eq_branchingInequalities hn] at hz
  obtain ⟨r, d₀, d₁⟩ := z
  obtain ⟨k1, k2, k3, k4, -⟩ := hz
  simp only [latticePoint] at k1 k2 k3 k4
  have e1 : (n : ℤ) ≤ -r + 2 * d₀ + d₁ := by exact_mod_cast k1
  have e2 : 1 ≤ r := by exact_mod_cast k2
  have e3 : 2 * (n : ℤ) - n ^ 2 ≤ r + (1 - n) * d₀ + (2 - n) * d₁ := by exact_mod_cast k3
  have e4 : 0 ≤ d₁ := by exact_mod_cast k4
  have hn2 : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ (n : ℤ) - d₀ - d₁ := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (show (0 : ℤ) < n - 3 by omega) (show (0 : ℤ) < -(n - d₀ - d₁) by omega)]
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d₀ by omega)
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le e4
  have hcase : (b + c = n ∧ b = a) ∨ (b + c < n ∧ a + (n - b - c) ≤ b) := by
    by_cases hm0 : (n : ℤ) - b - c = 0
    · left
      have hd : (c : ℤ) = n - b := by omega
      rw [hd] at e3
      have : (b : ℤ) ≤ a := by nlinarith
      omega
    · right; omega
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_tree n a b c (by omega) hcase
  exact ⟨t, ht, by simp [countVector, latticePoint, h1, h2, h3]⟩

end Domains.Biology.ComputationalBiology.RNABranchingPolytope
