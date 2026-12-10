/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT38] DIRECTED HAMILTONIAN CIRCUIT
(comment: NP-complete for planar digraphs, citing Plesník's 1978 manuscript);
J. Plesník, "The NP-completeness of the Hamiltonian cycle problem in planar digraphs with
degree bound two", Information Processing Letters 8(4) (1979), 199-201,
doi:10.1016/0020-0190(79)90023-1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit

/-!
# DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) is NP-complete

An instance is a directed graph `G = (V, A)` without loops or multiple arcs that is planar and
in which every vertex has in-degree at most 2 and out-degree at most 2. The question is whether
`G` has a directed Hamiltonian circuit: a directed cycle through every vertex exactly once.
Plesník (1979) proved this NP-complete, improving the bound 3 of Garey, Johnson and Tarjan.

The digraph has vertices `Fin n` and is given by its arc list (`(u, v)` is the arc `u → v`);
opposite arcs `u → v` and `v → u` may both be present. A digraph is planar when its underlying
undirected graph is, so planarity is the shared MathlibExt predicate `SimpleGraph.IsPlanar`
applied to `Cslib.Complexity.Karp.edgeGraph n A`, the simple graph joining `u` and `v` when
either arc is present. The instance type, the base well-formedness (at least one vertex,
distinct loop-free arcs in range) and the directed Hamiltonian circuit are those of
`HamiltonianCycleDirectedDefs`, reused unchanged: a circuit is a list of all vertices in which
consecutive vertices, including the last and the first, are joined by an arc in the forward
direction. `PlanarDegreeTwoDirectedHamiltonianCircuitDefs` adds only planarity and the degree
bounds.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted planarDegreeTwoDirectedHamiltonianCircuit_mem_NP :
    planarDegreeTwoDirectedHamiltonianCircuitDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT38]; Plesník (1979). -/
public theorem_wanted satDec_polyManyOneRed_planarDegreeTwoDirectedHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarDegreeTwoDirectedHamiltonianCircuitDec

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit
