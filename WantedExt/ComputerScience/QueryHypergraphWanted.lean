/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.SafeConjunctiveQueries
public import CSLibExt.Databases.ConjunctiveQueryCores
public import MathlibExt.Analysis.Convex.LinearProgrammingDuality

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The vertices of the query hypergraph: each query variable occurs once. -/
def Query.hypergraphVertices (Q : Query) : Finset ℕ :=
  Q.varOrder.toFinset

/-- One hyperedge per atom, containing its distinct variables. Atoms with the same
variable set retain separate indices; constants contribute no vertices. -/
def Query.hypergraphEdges (Q : Query) (a : Q.atoms) : Finset ℕ :=
  (a.val.2.flatMap Term.vars).toFinset

/-- Nonnegative variable weights covering every atom by weight at least one.
Weights outside the query's vertex set are irrelevant. -/
def Query.IsFractionalVertexCover (Q : Query) (v : ℕ → ℝ) : Prop :=
  (∀ x ∈ Q.hypergraphVertices, 0 ≤ v x) ∧
    ∀ a : Q.atoms, 1 ≤ ∑ x ∈ Q.hypergraphEdges a, v x

/-- Nonnegative atom weights whose total at each incident variable is at most one. -/
def Query.IsFractionalEdgePacking (Q : Query) (u : Q.atoms → ℝ) : Prop :=
  (∀ a, 0 ≤ u a) ∧
    ∀ x ∈ Q.hypergraphVertices,
      (∑ a : Q.atoms, if x ∈ Q.hypergraphEdges a then u a else 0) ≤ 1

/-- Total weights of the fractional vertex covers of the query hypergraph. -/
def Query.fractionalVertexCoverValues (Q : Query) : Set ℝ :=
  {t | ∃ v : ℕ → ℝ, Q.IsFractionalVertexCover v ∧
    t = ∑ x ∈ Q.hypergraphVertices, v x}

/-- Total weights of the fractional edge packings of the query hypergraph. -/
def Query.fractionalEdgePackingValues (Q : Query) : Set ℝ :=
  {t | ∃ u : Q.atoms → ℝ, Q.IsFractionalEdgePacking u ∧ t = ∑ a : Q.atoms, u a}

/-- **Query hypergraph and fractional vertex covering number.** The number `τ*(Q)`
is the attained minimum total fractional vertex cover weight of the query hypergraph,
bundled with its defining conditions and its equal attained maximum fractional edge
packing weight, as characterized by linear programming duality.

`hQ` requires a nonempty, schema-typed body and a variable-only, range-restricted head;
`hfull` requires every body variable in the head; `hnoSelfJoins` requires distinct
relation names. The vertex and atom sets are finite because the query uses finite lists.
`hatomVars` requires a variable in every atom. Variables repeated within an atom count
once, and different atoms with the same variable set retain separate indices.

This vertex covering and edge packing problem is used in the MPC lower bound;
the AGM bound instead uses fractional edge covering.

Source: P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query
Processing*, PODS 2013, Section 2, "Vertex Cover and Edge Packing", and Figure 1,
<https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf>. -/
public def_wanted Query.fractionalVertexCoverNumber
    (S : Schema) (Q : Query) (hQ : Q.Admissible S)
    (hfull : ∀ x ∈ Q.bodyVars, x ∈ Q.headVars)
    (hnoSelfJoins : (Q.body.map Prod.fst).Nodup)
    (hatomVars : ∀ a : Q.atoms, (Q.hypergraphEdges a).Nonempty) :
    {τ : ℝ // IsLeast Q.fractionalVertexCoverValues τ ∧
      IsGreatest Q.fractionalEdgePackingValues τ}

end Cslib.Databases.ConjunctiveQueries.WithConstants
