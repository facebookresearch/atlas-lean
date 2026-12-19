/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# Free-connex acyclic conjunctive queries

The hypergraph `H(Q)` of a conjunctive query `Q` has the variables of `Q` as vertices and, for
each atom, the set of variables occurring in it as a hyperedge; `free(Q)` is the set of variables
of the head. The query `Q` is *acyclic* if `H(Q)` has a join tree, and *free-connex* if both
`H(Q)` and the hypergraph obtained by adding `free(Q)` as a hyperedge have join trees. A
*head-path* of `Q` is a chordless path `(x, z₁, …, z_k, y)` in `H(Q)`, with `k ≥ 1`, whose ends
are free and whose inner variables are not.

## Main definitions

* `Query.IsAcyclic`: `H(Q)` has a join tree.
* `Query.IsFreeConnex`: `H(Q)` and `H(Q)` with the hyperedge `free(Q)` added have join trees.
* `Query.AppearTogether`: two variables occur in a common atom.
* `Query.IsHeadPath`: head-paths.

## Implementation notes

Join trees are those of `Cslib.Databases.AcyclicSchema.HasJoinTree`, with one node for each
distinct body atom (`Query.atoms`). Two atoms with the same set of variables give two nodes; a
join tree on the distinct sets extends to one on the atoms, by attaching each repeated set to a
copy, and conversely, so acyclicity is the same. An atom without variables gives a node with the
empty set, which can be attached to any node. Constants contribute no vertices; the source's
queries have none. A query with no atom has no join tree, since a tree has at least one node.

## References

* N. Carmeli and M. Kröll, *Enumeration complexity of conjunctive queries with functional
  dependencies*, Proceedings of ICDT 2018; arXiv:1712.07880, Section 2, "Hypergraphs" and
  "Classes of CQs", where the head-path characterization is credited to Bagan, Durand and
  Grandjean.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

open Cslib.Databases.AcyclicSchema (HasJoinTree)

/-- **Acyclic conjunctive queries.** A query `Q` is acyclic when its hypergraph `H(Q)`, whose
vertices are the variables of `Q` and whose hyperedges are the sets of variables of its atoms,
has a join tree (`HasJoinTree`): a tree on the atoms in which every variable shared by two atoms
occurs in every atom on the path between them. The nodes are the distinct body atoms of `Q`
(`Query.atoms`), and constants contribute no vertices. A query with no atom is not acyclic here,
since a tree has at least one node.

Source: N. Carmeli and M. Kröll, *Enumeration complexity of conjunctive queries with functional
dependencies*, ICDT 2018; arXiv:1712.07880, Section 2, "Hypergraphs" (join trees and acyclic
hypergraphs) and "Classes of CQs" (the hypergraph `H(Q)` and acyclic queries). -/
def Query.IsAcyclic (Q : Query) : Prop :=
  HasJoinTree fun a : Q.atoms => (a.val.2.flatMap Term.vars).toFinset

/-- **Free-connex conjunctive queries.** A query `Q` is free-connex when both its hypergraph
`H(Q) = (V, E)` and the hypergraph `(V, E ∪ {free(Q)})` are acyclic, where `free(Q)` is the set
of variables of the head of `Q`. The join tree of the second hypergraph has one node for each
distinct body atom, with its set of variables, and one more node, `none`, with `free(Q)`.

Source: N. Carmeli and M. Kröll, *Enumeration complexity of conjunctive queries with functional
dependencies*, ICDT 2018; arXiv:1712.07880, Section 2, "Classes of CQs". -/
def Query.IsFreeConnex (Q : Query) : Prop :=
  Q.IsAcyclic ∧
    HasJoinTree fun o : Option Q.atoms =>
      o.elim Q.headVars.toFinset fun a => (a.val.2.flatMap Term.vars).toFinset

/-- **Variables appearing together.** Two variables `x` and `y` of a query `Q` appear together
in an atom (are neighbours in `H(Q)`) when some body atom of `Q` contains both.

Source: N. Carmeli and M. Kröll, *Enumeration complexity of conjunctive queries with functional
dependencies*, ICDT 2018; arXiv:1712.07880, Section 2, "Hypergraphs" (neighbours) and "Classes
of CQs" (head-paths). -/
def Query.AppearTogether (Q : Query) (x y : ℕ) : Prop :=
  ∃ a ∈ Q.body, x ∈ a.2.flatMap Term.vars ∧ y ∈ a.2.flatMap Term.vars

/-- **Head-paths.** A head-path of a query `Q` is a sequence of variables `(x, z₁, …, z_k, y)`
with `k ≥ 1`, given here by `x`, the list `zs = [z₁, …, z_k]` and `y`, such that:
* `x` and `y` are free, that is, variables of the head of `Q`;
* every `zᵢ` is a variable of `Q` (of its body) that is not free;
* the sequence is a chordless path in `H(Q)`: two succeeding variables appear together in some
  atom, and no two non-succeeding variables, at positions `i` and `j` with `i + 2 ≤ j`, appear
  together in an atom.

Source: N. Carmeli and M. Kröll, *Enumeration complexity of conjunctive queries with functional
dependencies*, ICDT 2018; arXiv:1712.07880, Section 2, "Classes of CQs". -/
def Query.IsHeadPath (Q : Query) (x : ℕ) (zs : List ℕ) (y : ℕ) : Prop :=
  zs ≠ [] ∧ x ∈ Q.headVars ∧ y ∈ Q.headVars ∧ (∀ z ∈ zs, z ∈ Q.bodyVars ∧ z ∉ Q.headVars) ∧
    (∀ i j : Fin (x :: zs ++ [y]).length, j.val = i.val + 1 →
      Q.AppearTogether (x :: zs ++ [y])[i] (x :: zs ++ [y])[j]) ∧
    ∀ i j : Fin (x :: zs ++ [y]).length, i.val + 2 ≤ j.val →
      ¬ Q.AppearTogether (x :: zs ++ [y])[i] (x :: zs ++ [y])[j]

end Cslib.Databases.ConjunctiveQueries.WithConstants
