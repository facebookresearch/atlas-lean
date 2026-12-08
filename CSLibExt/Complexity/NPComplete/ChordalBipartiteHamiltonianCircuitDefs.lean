/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# HAMILTONIAN CIRCUIT on chordal bipartite graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitWanted` use, moved here so that
their proofs can import them.

INSTANCE: a chordal bipartite graph `G = (V, E)`, that is, a bipartite graph in which every
cycle of length at least `6` has a chord.
QUESTION: does `G` contain a Hamiltonian circuit?

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs` ([GT37]: a simple graph on
`Fin n` given by an edge list; a Hamiltonian circuit needs at least three vertices). The
restriction adds that the graph is chordal bipartite: bipartite, as Mathlib's
`SimpleGraph.IsBipartite` (`Colorable 2`), and without a chordless cycle of length at least `6`,
that is, no cycle graph `Cₖ` with `k ≥ 6` is an induced subgraph (Mathlib's
`SimpleGraph.cycleGraph` and `SimpleGraph.IsIndContained`; a cycle has a chord exactly when its
vertices do not induce a cycle graph).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT;
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298, doi:10.1016/0012-365X(95)00057-4.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance whose graph is
bipartite and has no induced cycle of length at least `6`. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ (Graph i).IsBipartite ∧
    ∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on chordal bipartite graphs as a decision problem over bitstrings. -/
noncomputable def chordalBipartiteHamiltonianCircuitDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuit
