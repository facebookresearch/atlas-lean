/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs

/-!
# HAMILTONIAN PATH on 5-regular graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.HamiltonianPathFiveRegularWanted` use, moved here so that their
proofs can import them.

INSTANCE: a finite simple undirected graph `G = (V, E)` in which every vertex has degree `5` (ISGCI
class `gc_1104`).
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (endpoints
not specified)?

This is HAMILTONIAN PATH (Garey and Johnson [GT39]) restricted to 5-regular graphs; Picouleau (1994)
proves it NP-complete for every fixed degree `k ≥ 3`. The instance type, the graph, the parent
well-formedness condition and the question are those of `HamiltonianPathUndirectedWanted`
(`HamiltonianPathUndirectedInstance`: vertex count and edge list on `Fin n`; `Graph`;
`HamiltonianPathUndirected.WellFormed`: `0 < n` and a simple edge list;
`HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible`: a list of all vertices without
repetition whose consecutive entries are adjacent), reused unchanged; `WellFormed` adds the class
conditions. Regularity is Mathlib's `SimpleGraph.IsRegularOfDegree` (every vertex has degree `5`),
as in `PlanarFourRegularThreeColorabilityWanted` and `CubicChromaticIndexWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
C. Picouleau, "Complexity of the hamiltonian cycle in regular graph problem", Theoretical
Computer Science 131 (1994), 463-473, doi:10.1016/0304-3975(94)90185-6 ("we prove that for
any fixed k ≥ 3, deciding whether a k-regular graph has a hamiltonian cycle (or path) is a
NP-complete problem");
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegular

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph)

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance (`0 < n`, a simple
graph given by an edge list) that is 5-regular. -/
def WellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ (Graph i).IsRegularOfDegree 5

open Classical in
/-- HAMILTONIAN PATH on 5-regular graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathFiveRegularDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFiveRegular
