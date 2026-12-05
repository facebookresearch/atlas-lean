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
# HAMILTONIAN PATH on cubic graphs: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.HamiltonianPathCubicWanted`
use, moved here so that their proofs can import them.

INSTANCE: a cubic graph `G = (V, E)`, i.e. every vertex has degree exactly `3`.
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (the
endpoints are not specified)?

This is HAMILTONIAN PATH on the ISGCI class `gc_1100` (cubic: "every vertex in `G` has degree
`3`"). The instance, its well-formedness (a simple graph on `Fin n`, `n ≥ 1`, given by an edge list)
and the question (a list of all vertices, each once, consecutive vertices adjacent) are those of
`WantedExt.Complexity.NPComplete.HamiltonianPathUndirectedWanted` ([GT39]). The restriction adds
Mathlib's `SimpleGraph.IsRegularOfDegree 3`.

Garey and Johnson record HAMILTONIAN PATH as NP-complete for planar, cubic, 3-connected graphs
([GT39], comment, from [GT37] and Garey, Johnson and Tarjan); those are cubic graphs, so the
restriction to cubic graphs is NP-complete as well.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hamiltonianPathCubicDec` in `Cslib.Complexity.NP`,
and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to
`hamiltonianPathCubicDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 199, problem [GT39] HAMILTONIAN PATH,
comment: "Remains NP-complete under restrictions (1) and (2) for HAMILTONIAN CIRCUIT", where
restriction (1) of [GT37] is "if `G` is planar, cubic, 3-connected, and has no face with fewer
than 5 edges" [Garey, Johnson and Tarjan, 1976a];
M. R. Garey, D. S. Johnson and R. E. Tarjan, "The planar Hamiltonian circuit problem is
NP-complete", SIAM Journal on Computing 5 (1976), 704-714, doi:10.1137/0205049;
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1100` (cubic),
problem Hamiltonian path: NP-complete.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance whose graph is
cubic (every vertex has degree exactly `3`). -/
def CubicWellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsRegularOfDegree 3

open Classical in
/-- HAMILTONIAN PATH on cubic graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianPathCubicDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (CubicWellFormed i ∧ HamiltonianPathUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
