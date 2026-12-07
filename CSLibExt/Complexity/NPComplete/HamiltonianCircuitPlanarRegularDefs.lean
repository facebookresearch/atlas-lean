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
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# HAMILTONIAN CIRCUIT on planar k-regular graphs (k = 4, 5): definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.

For `k = 4` and for `k = 5`: INSTANCE: a finite simple undirected graph `G = (V, E)` that is
planar and `k`-regular (every vertex has degree `k`). QUESTION: does `G` contain a Hamiltonian
circuit?

This is HAMILTONIAN CIRCUIT ([GT37], stated on `main` as
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs`) restricted to planar
`k`-regular graphs, one decision problem for each `k`. The instance type, the graph, the parent's
well-formedness (at least one vertex, simple edge list on `Fin n`) and the question (`3 ≤ n` and
Mathlib's `SimpleGraph.IsHamiltonian`) are the parent's; the restriction adds to `WellFormed`
that the graph is planar, the shared MathlibExt predicate `SimpleGraph.IsPlanar` (a crossing-free
straight-line drawing; by Fáry's theorem this is planarity for finite simple graphs, as in
`PlanarDegreeFourThreeColorabilityWanted`), and `k`-regular, Mathlib's
`SimpleGraph.IsRegularOfDegree k`. Picouleau proves NP-completeness for `k = 4` and `k = 5` (for
`k = 3` it is Garey, Johnson and Tarjan's planar cubic case; for `k ≥ 6` no planar `k`-regular
graph exists). Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
C. Picouleau, "Complexity of the Hamiltonian cycle in regular graph problem", Theoretical
Computer Science 131(2) (1994), 463-473, doi:10.1016/0304-3975(94)90185-6 (abstract: "When the
k-regular graph is planar, deciding whether the graph has a hamiltonian cycle (or path) was
proved NP-complete for k = 3 and polynomial for k ≥ 6. We prove that for k = 4 and k = 5 the
problem is NP-complete.");
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT (the parent
problem);
ISGCI, *Information System on Graph Classes and their Inclusions*, classes "4-regular ∩ planar"
(gc_1103) and "5-regular ∩ planar" (gc_1106), problem Hamiltonian cycle: NP-complete, with the
reference to Picouleau (1994).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

open Classical in
/-- Well-formedness of an instance for a fixed `k`: a well-formed HAMILTONIAN CIRCUIT instance
(at least one vertex, simple edge list on `Fin n`) whose graph is planar and `k`-regular. -/
def WellFormed (k : ℕ) (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ (Graph i).IsPlanar ∧ (Graph i).IsRegularOfDegree k

open Classical in
/-- HAMILTONIAN CIRCUIT on planar `k`-regular graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitPlanarRegularDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular
