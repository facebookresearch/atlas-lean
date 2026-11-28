/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLIQUE GRAPH (clique graph recognition) is NP-complete

Source:
L. Alcón, L. Faria, C. M. H. de Figueiredo and M. Gutierrez, "The complexity of clique graph
recognition", Theoretical Computer Science 410(21-23) (2009), 2072-2083,
doi:10.1016/j.tcs.2009.01.018.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Defs.Unbundled

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

/-!
# CLIQUE GRAPH (clique graph recognition) is NP-complete

INSTANCE: a graph `G = (V, E)` (finite, simple, undirected). QUESTION: is there a graph `H`
such that `G = K(H)`? Here a clique of `H` is a maximal complete set of vertices, and the
clique graph `K(H)` is the intersection graph of the cliques of `H`: one vertex per clique,
two cliques adjacent when they share a vertex. Alcón, Faria, de Figueiredo and Gutierrez
(2009) proved this problem, CLIQUE GRAPH, NP-complete (membership via the Roberts-Spencer
characterization; hardness from a version of 3SAT).

The graph `G` is given by an edge list on `Fin n`. A complete set of `H` is Mathlib's
`SimpleGraph.IsClique` on `Set V`, and a clique in the source's sense (a maximal complete
set) is `Maximal H.IsClique`, Mathlib's formulation of a maximal clique
(`SimpleGraph.isMaximalClique_iff`). `cliqueGraph H` has the maximal cliques of `H` as its
vertices; two distinct maximal cliques are adjacent when their intersection is nonempty
(`SimpleGraph.fromRel` adds distinctness and symmetry). `G = K(H)` is read up to graph
isomorphism (`≃g`), and `H` ranges over all finite simple graphs, each isomorphic to a graph
on some `Fin m`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev CliqueGraphRecognitionInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CliqueGraphRecognitionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- The clique graph `K(H)`: the intersection graph of the maximal cliques of `H`. Its
vertices are the maximal cliques of `H`; two distinct maximal cliques are adjacent when they
share a vertex. -/
def cliqueGraph {V : Type*} (H : SimpleGraph V) :
    SimpleGraph {s : Set V // Maximal H.IsClique s} :=
  SimpleGraph.fromRel fun s t => ((s : Set V) ∩ t).Nonempty

/-- Well-formedness of an instance: the edge list describes a simple graph (no duplicate
edges in either orientation, no self-loops, endpoints in range). -/
def WellFormed (i : CliqueGraphRecognitionInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- `G` is a clique graph: `G` is isomorphic to `K(H)` for some finite simple graph `H`. -/
def CliqueGraphRecognitionFeasible (i : CliqueGraphRecognitionInstance) : Prop :=
  ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), Nonempty (Graph i ≃g cliqueGraph H)

open Classical in
/-- CLIQUE GRAPH as a decision problem over bitstrings. -/
noncomputable def cliqueGraphRecognitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CliqueGraphRecognitionInstance) x with
  | some i => decide (WellFormed i ∧ CliqueGraphRecognitionFeasible i)
  | none => false

/-- **CLIQUE GRAPH (clique graph recognition) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted cliqueGraphRecognition_mem_NP :
    cliqueGraphRecognitionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CLIQUE GRAPH (clique graph recognition).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Alcón, Faria, de Figueiredo and Gutierrez (2009). -/
public theorem_wanted satDec_polyManyOneRed_cliqueGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueGraphRecognitionDec

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
