/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Empty
public import Mathlib.ModelTheory.Syntax

/-!
# E-graphs

Willsey, Nandi, Wang, Flatt, Tatlock and Panchekha, *egg: Fast and extensible equality
saturation*, Proc. ACM Program. Lang. 5 (POPL), Article 23, 2021, Section 2.1.1
(Figure 1, Definitions 2.1, 2.2 and 2.3, Figure 2), define e-graphs, canonical e-class ids and
e-nodes, and the terms an e-graph represents.

The function symbols, each with an arity, are those of a first-order language `L`: a symbol of
arity `m` is an element of `L.Functions m` (relation symbols are not used). Terms are the
closed terms `L.Term Empty` of Mathlib's model theory, whose only constructor that can occur is
`FirstOrder.Language.Term.func`: a constant `f`, or `f(t₁, …, tₘ)` with `m ≥ 1`. E-class ids
are the elements of a type `I`, used only through equality. An e-node `ENode L I` is a symbol of
arity `m` with `m` e-class ids as children, and an e-class `EClass L I` is a nonempty finite set
of e-nodes.

An `EGraph L I` is a triple `(U, M, H)` of a union-find structure `U`, an e-class map `M` from
ids to e-classes with `a ≡ b` iff `M[a] = M[b]`, and a hashcons `H`, a partial map from e-nodes
to ids. The union-find structure stores an equivalence relation on ids with a function `find`
such that `find a = find b` iff the ids are equivalent; following the source, where `find`
canonicalizes ids, `find a` is moreover required to be equivalent to `a` (`find` returns a
representative of the class of `a`). Together these give `find (find a) = find a`, so `find a`
is canonical, and `M[find a] = M[a]`. Canonical ids and e-nodes are `EGraph.IsCanonicalId` and
`EGraph.IsCanonicalENode`. Representation of terms is the deferred `EGraph.representation`,
whose type `EGraph.Representation` records the three recursive clauses of Definition 2.3; as
each clause for a term `f(t₁, …, tₘ)` only refers to the strict subterms `tᵢ`, these clauses
determine the three relations by induction on terms.

The ids of an e-graph are all the elements of `I`; the source's e-graphs are finite, but the
definition does not use finiteness, which is not assumed here.
-/

@[expose] public section

namespace WantedExt.ComputerScience.EGraphsWanted

open FirstOrder FirstOrder.Language

universe u v w

/-- **E-node.** For function symbols given by the first-order language `L` and e-class ids in
`I`, an e-node is a function symbol `f` of some arity `m` together with `m` e-class ids
`a₁, …, aₘ` as its children: it is `f` when `m = 0` and `f(a₁, …, aₘ)` when `m ≥ 1`. -/
structure ENode (L : Language.{u, v}) (I : Type w) where
  /-- The arity `m` of the function symbol. -/
  arity : ℕ
  /-- The function symbol `f`, of arity `m`. -/
  symbol : L.Functions arity
  /-- The children `a₁, …, aₘ`, which are e-class ids. -/
  children : Fin arity → I

/-- **E-class.** An e-class is a nonempty finite set of e-nodes. -/
abbrev EClass (L : Language.{u, v}) (I : Type w) : Type (max u w) :=
  {s : Finset (ENode L I) // s.Nonempty}

/-- **Union-find structure.** A union-find structure on e-class ids in `I` stores an
equivalence relation `≡_id` on the ids together with a function `find` such that
`find a = find b` if and only if `a ≡_id b`, and, as in the source, where `find` canonicalizes
ids, `find a ≡_id a`: `find` returns a representative of the equivalence class of its input.
Together these conditions give `find (find a) = find a`, so `find a` is a canonical id. -/
structure UnionFind (I : Type w) where
  /-- The stored equivalence relation `≡_id` on e-class ids. -/
  rel : I → I → Prop
  /-- The stored relation is an equivalence relation. -/
  equivalence : Equivalence rel
  /-- The function `find`. -/
  find : I → I
  /-- `find a = find b` if and only if `a ≡_id b`. -/
  find_eq_find_iff : ∀ a b, find a = find b ↔ rel a b
  /-- `find` returns a representative of the class of its input: `a ≡_id find(a)`. -/
  rel_find : ∀ a, rel a (find a)

/-- **E-graph.** An e-graph is a triple `(U, M, H)` where `U` is a union-find structure
storing an equivalence relation `≡_id` on the e-class ids, the e-class map `M` maps e-class ids
to e-classes with `a ≡_id b` if and only if `M[a] = M[b]`, and the hashcons `H` maps e-nodes to
e-class ids (a partial map: `H n = none` when `n` is not a key). -/
structure EGraph (L : Language.{u, v}) (I : Type w) where
  /-- The union-find structure `U`. -/
  U : UnionFind I
  /-- The e-class map `M`. -/
  M : I → EClass L I
  /-- Equivalent ids, and only those, have the same e-class: `a ≡_id b ↔ M[a] = M[b]`. -/
  rel_iff_M_eq : ∀ a b, U.rel a b ↔ M a = M b
  /-- The hashcons `H`, a partial map from e-nodes to e-class ids. -/
  H : ENode L I → Option I

namespace EGraph

variable {L : Language.{u, v}} {I : Type w}

/-- **The e-class an id refers to.** In an e-graph `(U, M, H)`, the e-class id `a` refers to
the e-class `M[find(a)]`. -/
def eclassOf (g : EGraph L I) (a : I) : EClass L I :=
  g.M (g.U.find a)

/-- **Canonical e-class id.** In an e-graph `(U, M, H)`, an e-class id `a` is canonical if
`find(a) = a`. -/
def IsCanonicalId (g : EGraph L I) (a : I) : Prop :=
  g.U.find a = a

/-- **Canonicalization of an e-node.** In an e-graph `(U, M, H)`,
`canonicalize(f(a₁, a₂, …)) = f(find(a₁), find(a₂), …)`. -/
def canonicalize (g : EGraph L I) (n : ENode L I) : ENode L I where
  arity := n.arity
  symbol := n.symbol
  children := fun i => g.U.find (n.children i)

/-- **Canonical e-node.** In an e-graph `(U, M, H)`, an e-node `n` is canonical if
`n = canonicalize(n)`. -/
def IsCanonicalENode (g : EGraph L I) (n : ENode L I) : Prop :=
  n = g.canonicalize n

/-- **Representation relations of an e-graph.** For an e-graph `(U, M, H)`, relations saying
when the e-graph, an e-class or an e-node represents a closed term, subject to the recursive
clauses: the e-graph represents a term if one of its e-classes `M[a]` does; an e-class `c`
represents a term if one of its e-nodes does; and an e-node `f(a₁, …, aₘ)` represents a term
`t` if `t = f(t₁, …, tₘ)`, with the same function symbol, where each e-class `M[aᵢ]`
represents `tᵢ`. -/
structure Representation (g : EGraph L I) where
  /-- The terms the e-graph represents. -/
  graph : L.Term Empty → Prop
  /-- The terms each e-class represents. -/
  eclass : EClass L I → L.Term Empty → Prop
  /-- The terms each e-node represents. -/
  enode : ENode L I → L.Term Empty → Prop
  /-- An e-graph represents a term if and only if one of its e-classes does. -/
  graph_iff : ∀ t, graph t ↔ ∃ a, eclass (g.M a) t
  /-- An e-class represents a term if and only if one of its e-nodes does. -/
  eclass_iff : ∀ c t, eclass c t ↔ ∃ n ∈ c.1, enode n t
  /-- An e-node `f(a₁, …, aₘ)` represents `t` if and only if `t = f(t₁, …, tₘ)` with each
  e-class `M[aᵢ]` representing `tᵢ`. -/
  enode_iff : ∀ (n : ENode L I) t, enode n t ↔
    ∃ ts : Fin n.arity → L.Term Empty,
      t = Term.func n.symbol ts ∧ ∀ i, eclass (g.M (n.children i)) (ts i)

/-- **Representation of terms in an e-graph.** Fix function symbols with arities (those of
`L`) and opaque e-class ids in `I`. An e-node is `f` or `f(a₁, …, aₘ)` with ids as children, an
e-class is a nonempty finite set of e-nodes, and an e-graph `(U, M, H)` consists of a
union-find structure `U` storing an equivalence relation `≡_id` on ids with
`find(a) = find(b) ↔ a ≡_id b` and, since `find` canonicalizes ids in the source,
`find(a) ≡_id a`; an e-class map `M` from ids to e-classes with `a ≡_id b ↔ M[a] = M[b]`; and a
hashcons `H` from e-nodes to ids (its canonical ids and e-nodes are `IsCanonicalId` and
`IsCanonicalENode`). For an e-graph, representation of terms is defined recursively: the
e-graph represents a term if one of its e-classes `M[a]` does; an e-class represents a term if
one of its e-nodes does; and an e-node `f(a₁, a₂, …)` represents a term `f(t₁, t₂, …)` if each
e-class `M[aᵢ]` represents `tᵢ`. This is the representation relation of Willsey, Nandi, Wang,
Flatt, Tatlock and Panchekha, *egg: Fast and extensible equality saturation*, POPL 2021,
Definition 2.3, for the e-graphs of their Definition 2.1 with the canonicalization of their
Definition 2.2. -/
def_wanted representation (g : EGraph L I) : Representation g

end EGraph

end WantedExt.ComputerScience.EGraphsWanted
