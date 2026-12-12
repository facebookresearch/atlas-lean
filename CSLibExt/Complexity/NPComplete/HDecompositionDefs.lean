/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# H-DECOMPOSITION: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.HDecompositionWanted` use,
moved here so that their proofs can import them.

For a fixed graph `H`: INSTANCE: a graph `G = (V, E)`. QUESTION: does `G` have an
`H`-decomposition, that is, a partition of `E` into subgraphs isomorphic to `H`? Dor and Tarsi
prove this NP-complete whenever `H` has a connected component with at least three edges
(for connected `H` this was Holyer's conjecture).

`H` is not part of the instance: it is the pattern `(m, hs)` (vertices `Fin m`, simple edge list
`hs`), a parameter of the decision problem `hDecompositionDec m hs`, and the statements of
`HDecompositionWanted` are stated for every pattern satisfying `ValidPattern`: `hs` is a simple edge
list and some connected component of `H` (Mathlib's `SimpleGraph.ConnectedComponent.toSimpleGraph`,
the subgraph of `H` induced on the component) has at least three edges.

A subgraph of `G` isomorphic to `H` is the image of a Mathlib `SimpleGraph.Copy` of `H` in `G`
(an injective map of vertices sending edges to edges); its edge set is the image of `H`'s edge
set under `Sym2.map`. An `H`-decomposition is a finite family of copies whose edge sets
partition `E`: every edge of `G` lies in the edge set of exactly one copy.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
D. Dor and M. Tarsi, "Graph decomposition is NP-complete: a complete proof of Holyer's
conjecture", SIAM Journal on Computing 26 (1997), 1166-1187, doi:10.1137/S0097539792229507.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HDecomposition

/-- An instance: vertex count `n` of `G` (vertices `Fin n`) and the edge list of `G`. -/
abbrev HDecompositionInstance := ℕ × List (ℕ × ℕ)

/-- The graph `G` of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : HDecompositionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- The pattern graph `H = (m, hs)` as a `SimpleGraph (Fin m)`. -/
def Pattern (m : ℕ) (hs : List (ℕ × ℕ)) : SimpleGraph (Fin m) :=
  Cslib.Complexity.Karp.edgeGraph m hs

/-- **Patterns with a component of at least three edges.** A pattern $(m, hs)$ is valid when $hs$
has no repeated edges (in either orientation) and no loops and every endpoint is below $m$, and some
connected component of the pattern graph $H$ has at least three edges, the case of Dor and Tarsi
(1997). -/
def ValidPattern (m : ℕ) (hs : List (ℕ × ℕ)) : Prop :=
  (hs.Nodup ∧ ∀ e ∈ hs, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ hs) ∧
    ∃ c : (Pattern m hs).ConnectedComponent, 3 ≤ c.toSimpleGraph.edgeSet.ncard

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : HDecompositionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- `G` has an `H`-decomposition: some finite family of copies of `H` in `G` whose edge sets
partition the edge set of `G`. -/
def HDecompositionFeasible (m : ℕ) (hs : List (ℕ × ℕ)) (i : HDecompositionInstance) : Prop :=
  ∃ k : ℕ, ∃ f : Fin k → (Pattern m hs).Copy (Graph i),
    ∀ e ∈ (Graph i).edgeSet, ∃! j : Fin k, e ∈ Sym2.map (f j) '' (Pattern m hs).edgeSet

open Classical in
/-- H-DECOMPOSITION for the fixed pattern `H = (m, hs)` as a decision problem over
bitstrings. -/
noncomputable def hDecompositionDec (m : ℕ) (hs : List (ℕ × ℕ)) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := HDecompositionInstance) x with
  | some i => decide (WellFormed i ∧ HDecompositionFeasible m hs i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HDecomposition
