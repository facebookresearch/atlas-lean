/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace WantedExt.Biology.ConvexColoringRecursionWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
open Polynomial

/-- A finite rooted tree, with vertices serving as distinct labels for its leaves. -/
structure RootedTree (n : ℕ) where
  graph : SimpleGraph (Fin n)
  root : Fin n
  isTree : graph.IsTree

/-- Edges oriented away from the root. -/
def Child {n : ℕ} (T : RootedTree n) (v u : Fin n) : Prop :=
  T.graph.Adj v u ∧ T.graph.dist T.root u = T.graph.dist T.root v + 1

open Classical in
noncomputable def children {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Child T v)

/-- Internal vertices have arbitrary out-degree at least two. -/
def IsPhylogenetic {n : ℕ} (T : RootedTree n) : Prop :=
  ∀ v, (children T v).card = 0 ∨ 2 ≤ (children T v).card

open Classical in
/-- Vertices of the pendant subtree rooted at `v`, including `v`. -/
noncomputable def descendants {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Relation.ReflTransGen (Child T) v)

open Classical in
noncomputable def subtreeLeaves {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  (descendants T v).filter (fun u => children T u = ∅)

/-- Connectedness of a vertex set in the existing graph model. -/
def ConnectedVertices {n : ℕ} (T : RootedTree n) (B : Finset (Fin n)) : Prop :=
  (T.graph.induce (B : Set (Fin n))).Preconnected

/-- Nonempty color classes, up to renaming; vertices outside their union are uncolored. -/
abbrev Coloring (n : ℕ) := Finset (Finset (Fin n))

/-- A partial convex extension covering every leaf; every color occurs on a leaf. -/
def IsExtension {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  (∀ B ∈ C, B ⊆ descendants T v ∧ (B ∩ subtreeLeaves T v).Nonempty ∧
    ConnectedVertices T B) ∧
  (∀ B ∈ C, ∀ D ∈ C, B ≠ D → Disjoint B D) ∧
  ∀ a ∈ subtreeLeaves T v, ∃ B ∈ C, a ∈ B

/-- Each class is the smallest connected set spanning the leaves of that color. -/
def IsMinimal {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  IsExtension T v C ∧
  ∀ B ∈ C, ∀ S ⊆ B, B ∩ subtreeLeaves T v ⊆ S → ConnectedVertices T S → B ⊆ S

open Classical in
/-- Restrict an ambient coloring to a vertex set, discarding empty classes. -/
noncomputable def restrictColoring {n : ℕ} (C : Coloring n) (S : Finset (Fin n)) :
    Coloring n :=
  (C.image (fun B => B ∩ S)).filter Finset.Nonempty

/-- A semiminimal extension is the restriction of a minimal extension of a larger
phylogenetic tree containing this subtree as a proper pendant subtree. The embedding
identifies all vertices and edges of the two subtrees, including their roots. -/
def IsSemiminimal {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  IsExtension T v C ∧
  ∃ (m : ℕ) (U : RootedTree m) (w : Fin m) (e : Fin n ↪ Fin m) (D : Coloring m),
    IsPhylogenetic U ∧ w ≠ U.root ∧ e v = w ∧
    (descendants T v).image e = descendants U w ∧
    (∀ a ∈ descendants T v, ∀ b ∈ descendants T v,
      U.graph.Adj (e a) (e b) ↔ T.graph.Adj a b) ∧
    IsMinimal U U.root D ∧ C.image (fun B => B.image e) =
      restrictColoring D (descendants U w)

/-- The root shares its color with exactly `j` child roots. -/
def SharesChildren {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) (j : ℕ) : Prop :=
  ∃ B ∈ C, v ∈ B ∧ (children T v ∩ B).card = j

/-- The number of minimal extensions at `v` with exactly `k` colors in which `v` is a leaf or `v`
shares its color with at least two of its children. -/
noncomputable def fCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsMinimal T v C ∧
    (children T v = ∅ ∨ ∃ j, 2 ≤ j ∧ SharesChildren T v C j)}

noncomputable def gCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsSemiminimal T v C ∧ SharesChildren T v C 1}

noncomputable def hCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsMinimal T v C ∧ ∀ B ∈ C, v ∉ B}

/-- The polynomial whose coefficient of `X ^ k` is `a k` for `k` from `0` to the number of leaves of
the subtree rooted at `v`, and `0` for larger `k`. -/
noncomputable def generatingPolynomial {n : ℕ} (T : RootedTree n) (v : Fin n)
    (a : ℕ → ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range ((subtreeLeaves T v).card + 1), monomial k (a k)

noncomputable def F {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (fCount T v)

noncomputable def G {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (gCount T v)

noncomputable def H {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (hCount T v)

/-- A partition of the leaves of the subtree rooted at `v` is convex when it is the leaf trace of
some extension (`IsExtension`): the blocks are exactly the intersections of its classes with those
leaves. -/
def IsConvexLeafPartition {n : ℕ} (T : RootedTree n) (v : Fin n)
    (P : Finpartition (subtreeLeaves T v)) : Prop :=
  ∃ C : Coloring n, IsExtension T v C ∧
    C.image (fun B => B ∩ subtreeLeaves T v) = P.parts

noncomputable def leafColoringCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {P : Finpartition (subtreeLeaves T v) //
    P.parts.card = k ∧ IsConvexLeafPartition T v P}

noncomputable def leafColoringTotal {n : ℕ} (T : RootedTree n) : ℕ :=
  ∑ k ∈ Finset.range ((subtreeLeaves T T.root).card + 1), leafColoringCount T T.root k

/-- A realization of an existing binary drawing using the general finite graph model. -/
def RepresentsBinary {α : Type} [DecidableEq α] {n : ℕ} (t : PlaneTree α)
    (T : RootedTree n) (e : Vert t ≃ Fin n) : Prop :=
  e (rootOf t) = T.root ∧
  (∀ a b, T.graph.Adj (e a) (e b) ↔ Adj t a b) ∧
  (leafFinset t).attach.image (fun a => e (leafVert t a.val a.property)) =
    subtreeLeaves T T.root

/-- **Generating-function recursion for convex colorings of rooted trees.** A finite
rooted phylogenetic tree may have any number of children at an internal vertex, at least
two. Colors are counted up to renaming. `fCount`, `gCount`, and `hCount` count the minimal
and semiminimal extensions described in the source; a leaf belongs to the first kind by
convention. Their generating polynomials have these counts as coefficients and zero
constant term. The leaf initialization and all three internal-node recurrences hold,
and the root's first and third kinds count convex leaf partitions and their total.

The `G` recurrence is written as a sum of products after clearing its denominators.
The `F` recurrence is written without subtraction over natural coefficients, using
`Polynomial.divX` for division by `x`; the exact-division identity is included explicitly.
Thus the identities also apply when numerical denominators vanish. The final clause
identifies the root counts with the imported binary-tree coloring counts whenever a
binary drawing is realized in this graph model, with distinct leaf labels.

Source: N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
arXiv:1602.02841 (2016), Lemma 1 and Theorem 2, Section 2.1,
doi:10.48550/arXiv.1602.02841; published in Lecture Notes in Computer Science 9797
(2016), 560–572, doi:10.1007/978-3-319-42634-1_45. -/
public theorem_wanted generatingFunction_recursion_and_root_count (n : ℕ) (T : RootedTree n)
    (hT : IsPhylogenetic T) :
    (∀ v k, (F T v).coeff k = fCount T v k ∧ (G T v).coeff k = gCount T v k ∧
      (H T v).coeff k = hCount T v k) ∧
    (∀ v, (F T v).coeff 0 = 0 ∧ (G T v).coeff 0 = 0 ∧ (H T v).coeff 0 = 0) ∧
    (∀ v, X * (F T v + G T v).divX = F T v + G T v) ∧
    (∀ v, children T v = ∅ → F T v = X ∧ G T v = 0 ∧ H T v = 0) ∧
    (∀ v, 2 ≤ (children T v).card →
      H T v = ∏ u ∈ children T v, (F T u + H T u)) ∧
    (∀ v, 2 ≤ (children T v).card →
      G T v = ∑ u ∈ children T v,
        (F T u + G T u) * ∏ w ∈ (children T v).erase u, (F T w + H T w)) ∧
    (∀ v, 2 ≤ (children T v).card →
      F T v + X * H T v + G T v =
        X * ∏ u ∈ children T v, (F T u + H T u + (F T u + G T u).divX)) ∧
    (∀ k, 1 ≤ k → leafColoringCount T T.root k = fCount T T.root k + hCount T T.root k) ∧
    leafColoringTotal T = (F T T.root).eval 1 + (H T T.root).eval 1 ∧
    (∀ (α : Type) [DecidableEq α] (t : PlaneTree α) (e : Vert t ≃ Fin n),
      t.leaves.Nodup → RepresentsBinary t T e →
      (∀ k, 1 ≤ k → convexColoringCount t k = fCount T T.root k + hCount T T.root k) ∧
      convexColoringTotal t = (F T T.root).eval 1 + (H T T.root).eval 1)

end WantedExt.Biology.ConvexColoringRecursionWanted
