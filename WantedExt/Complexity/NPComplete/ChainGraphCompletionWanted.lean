/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHAIN GRAPH COMPLETION is NP-complete

Source:
M. Yannakakis, "Computing the minimum fill-in is NP-complete", SIAM Journal on Algebraic and
Discrete Methods 2 (1981), 77-79, doi:10.1137/0602010;
A. Natanzon, R. Shamir and R. Sharan, "Complexity classification of some edge modification
problems", Discrete Applied Mathematics 113 (2001), 109-128,
doi:10.1016/S0166-218X(00)00391-7, Section 3.1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Finset.Card
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

/-!
# CHAIN GRAPH COMPLETION is NP-complete

INSTANCE: a bipartite graph `G = (P, Q, E)` with `E ⊆ P × Q`, the bipartition given, and a
nonnegative integer `K`.
QUESTION: can at most `K` edges between `P` and `Q` be added so that the result is a chain
graph, i.e., so that the neighborhoods `N(v)`, `v ∈ P`, are totally ordered by inclusion?

Natanzon, Shamir and Sharan (Section 3.1) define a bipartite graph `(P, Q, E)` to be a chain
graph if the vertices of `P` can be ordered `π(1), …, π(|P|)` with
`N(π(1)) ⊆ N(π(2)) ⊆ … ⊆ N(π(|P|))`, record that Yannakakis introduced the class and proved
CHAIN COMPLETION NP-complete, and note that the bipartition is part of the input. A finite
family of sets admits such an ordering exactly when any two of its members are comparable
under inclusion, which is how `IsChainGraph` states it.

The sides are `P = Fin p` and `Q = Fin q`; an edge is a pair `(a, b)` with `a ∈ P` and `b ∈ Q`,
as in `MaximumEdgeBicliqueWanted`. The completed graph is given by its edge set `F`, a finite
set of pairs containing the edges of `G`; the added edges are `F \ E`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the side sizes `p = |P|` and `q = |Q|`, the edges `(a, b)` with `a < p` and
`b < q`, and the bound `K`. -/
abbrev ChainGraphCompletionInstance := ℕ × ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edges are distinct pairs `(a, b)` with `a < p` and
`b < q`. -/
def WellFormed (i : ChainGraphCompletionInstance) : Prop :=
  i.2.2.1.Nodup ∧ ∀ e ∈ i.2.2.1, e.1 < i.1 ∧ e.2 < i.2.1

/-- The edge set `E ⊆ P × Q` of the instance. -/
def Edges (i : ChainGraphCompletionInstance) : Finset (Fin i.1 × Fin i.2.1) :=
  Finset.univ.filter fun e => ((e.1 : ℕ), (e.2 : ℕ)) ∈ i.2.2.1

/-- The bipartite graph with edge set `F ⊆ P × Q` is a chain graph: for any two vertices
`u, v ∈ P`, `N(u) ⊆ N(v)` or `N(v) ⊆ N(u)`. -/
def IsChainGraph {P Q : Type*} (F : Finset (P × Q)) : Prop :=
  ∀ u v : P, (∀ w, (u, w) ∈ F → (v, w) ∈ F) ∨ (∀ w, (v, w) ∈ F → (u, w) ∈ F)

/-- Adding at most `K` edges between `P` and `Q` gives a chain graph. -/
def ChainGraphCompletionFeasible (i : ChainGraphCompletionInstance) : Prop :=
  ∃ F : Finset (Fin i.1 × Fin i.2.1), Edges i ⊆ F ∧ (F \ Edges i).card ≤ i.2.2.2 ∧
    IsChainGraph F

open Classical in
/-- CHAIN GRAPH COMPLETION as a decision problem over bitstrings. -/
noncomputable def chainGraphCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ChainGraphCompletionInstance) x with
  | some i => decide (WellFormed i ∧ ChainGraphCompletionFeasible i)
  | none => false

/-- **CHAIN GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted chainGraphCompletion_mem_NP :
    chainGraphCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CHAIN GRAPH COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1981); Natanzon, Shamir and Sharan (2001),
Section 3.1. -/
public theorem_wanted satDec_polyManyOneRed_chainGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainGraphCompletionDec

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
