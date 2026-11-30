/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CIRCUIT for squares of graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, p. 199,
comment (3): "if G is the square of a graph", credited there to V. Chvátal (1976, private
communication);
P. Underground, "On graphs with Hamiltonian squares", Discrete Mathematics 21 (1978), 323,
doi:10.1016/0012-365X(78)90164-4 (deciding whether the square of a given graph is Hamiltonian is
NP-complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.GraphSquareRootWanted
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSquares

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-!
# HAMILTONIAN CIRCUIT for squares of graphs is NP-complete

INSTANCE: a graph `G = (V, E)` that is the square of a graph, i.e. `G = H²` for some graph `H`
on `V` (distinct vertices are adjacent in `H²` when their distance in `H` is `1` or `2`).
QUESTION: does `G` contain a Hamiltonian circuit?

This is restriction (3) of [GT37] HAMILTONIAN CIRCUIT in Garey and Johnson's comment. The
instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs` (a simple graph on `Fin n`,
`n > 0`, given by an edge list; a Hamiltonian circuit needs at least three vertices). The
restriction adds that the graph has a square root,
`GraphSquareRoot.GraphSquareRootFeasible` of
`WantedExt.Complexity.NPComplete.GraphSquareRootWanted`: some `H` on `Fin n` has
`H.square = G` (MathlibExt's `SimpleGraph.square`).

Underground proves that deciding whether the square of a given graph `H` is Hamiltonian is
NP-complete; computing `H²` from `H` takes polynomial time and gives an instance of this
problem. The root `H` is not part of the instance; it and a Hamiltonian circuit together are a
polynomial-size certificate, so the restriction does not affect membership in NP.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hamiltonianCircuitSquaresDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `hamiltonianCircuitSquaresDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance whose graph is
the square of a graph on the same vertices. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ GraphSquareRoot.GraphSquareRootFeasible i

open Classical in
/-- HAMILTONIAN CIRCUIT for squares of graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitSquaresDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

/-- **HAMILTONIAN CIRCUIT for squares of graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianCircuitSquares_mem_NP :
    hamiltonianCircuitSquaresDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN CIRCUIT for squares of graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37], comment (3); Underground
(1978). -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianCircuitSquares :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitSquaresDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitSquares
