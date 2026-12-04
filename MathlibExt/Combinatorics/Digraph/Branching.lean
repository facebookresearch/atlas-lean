/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation

/-!
# Branchings of a digraph

A *branching* of a digraph `D` is a subdigraph `B ≤ D` in which every vertex has at most one
outgoing arc. This is Definition 2.1 of Hujdurović, Husić, Milanič, Rizzi and Tomescu, who
state it for an acyclic `D` and use it on the containment digraph of the column supports of a
binary matrix.

## Main definitions

* `Digraph.IsBranching D B`: `B` is a branching of `D`.

## Main results

* `Digraph.isBranching_bot`: the digraph with no arcs is a branching of every digraph.
* `Digraph.IsBranching.reflTransGen_total`: two vertices reachable along `B` from a common
  vertex are comparable for reachability along `B`.

## Reference

A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu, *Perfect phylogenies via
branchings in acyclic digraphs and a generalization of Dilworth's theorem*, ACM Transactions on
Algorithms 14 (2018), no. 2, Article 20, <https://doi.org/10.1145/3182178>
(arXiv:1701.05492), Definition 2.1.
-/

@[expose] public section

namespace Digraph

variable {V : Type*}

-- The source's orientation bounds the outgoing arcs. Edmonds' branchings, such as CSLibExt's
-- `Cslib.Algorithms.Lean.Arborescence.IsBranching` on adjacency lists, bound the incoming arcs
-- and ask for acyclicity; `MathlibExt` cannot import that library.
/-- A **branching** of a digraph `D` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018,
Definition 2.1, stated there for an acyclic `D`) is a digraph `B` on the vertices of `D` whose
arcs are arcs of `D` (`B ≤ D`) and in which every vertex has at most one outgoing arc: if
`B.Adj u v` and `B.Adj u w` then `v = w`. -/
def IsBranching (D B : Digraph V) : Prop :=
  B ≤ D ∧ ∀ ⦃u v w : V⦄, B.Adj u v → B.Adj u w → v = w

namespace IsBranching

variable {D B : Digraph V}

-- The arcs of a branching are arcs of the digraph.
theorem le (hB : D.IsBranching B) : B ≤ D :=
  hB.1

-- The adjacency relation of a branching is right-unique (at most one outgoing arc).
theorem rightUnique (hB : D.IsBranching B) : Relator.RightUnique B.Adj :=
  hB.2

-- Two vertices reachable along a branching from a common vertex are comparable for
-- reachability along the branching (Mathlib's `Relation.ReflTransGen.total_of_right_unique`).
theorem reflTransGen_total (hB : D.IsBranching B) {u v w : V}
    (huv : Relation.ReflTransGen B.Adj u v) (huw : Relation.ReflTransGen B.Adj u w) :
    Relation.ReflTransGen B.Adj v w ∨ Relation.ReflTransGen B.Adj w v :=
  Relation.ReflTransGen.total_of_right_unique hB.rightUnique huv huw

end IsBranching

-- The digraph with no arcs is a branching of every digraph.
theorem isBranching_bot (D : Digraph V) : D.IsBranching ⊥ :=
  ⟨bot_le, fun _ _ _ h => h.elim⟩

end Digraph
