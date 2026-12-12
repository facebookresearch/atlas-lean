/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CYCLE (DIRECTED) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), HAMILTONIAN CIRCUIT
(directed); R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

/-!
# HAMILTONIAN CYCLE (DIRECTED) is NP-complete

A directed graph on vertices 0, …, n - 1, given by an explicit arc list. The question is
whether the graph has a directed Hamiltonian cycle: a permutation of all vertices in which
consecutive vertices, including the last and the first, are joined by arcs in the forward
direction.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **HAMILTONIAN CYCLE (DIRECTED) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianCycleDirected_mem_NP :
    hamiltonianCycleDirectedDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN CYCLE (DIRECTED).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), HAMILTONIAN CIRCUIT (directed); R. M. Karp, "Reducibility among
combinatorial problems" (1972). -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianCycleDirected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCycleDirectedDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
