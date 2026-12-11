/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LONGEST CIRCUIT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND28] LONGEST
CIRCUIT (transformation from HAMILTONIAN CIRCUIT);
R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of
Computer Computations*, Plenum Press (1972), 85-103,
doi:10.1007/978-1-4684-2001-2_9 (HAMILTONIAN CIRCUIT is NP-complete).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCircuitDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

/-!
# LONGEST CIRCUIT is NP-complete

INSTANCE: a graph `G = (V, E)`, a length `l(e) ∈ ℤ⁺` for each `e ∈ E`, and a positive integer
`K`. QUESTION: is there a simple circuit in `G` whose length (the sum of the lengths of its
edges) is `K` or more?

This is the edge-weighted problem; its special case with every length `1`, where the length of
a circuit is its number of edges, is `MetaMathlibExt.Complexity.NPComplete.LongestCycle`. With
unit lengths and `K = |V|` the question is HAMILTONIAN CIRCUIT, Garey and Johnson's
transformation. A simple circuit is Mathlib's `SimpleGraph.Walk.IsCycle` (a closed walk of
length at least three with no repeated vertex other than its endpoints).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **LONGEST CIRCUIT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted longestCircuit_mem_NP :
    longestCircuitDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LONGEST CIRCUIT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND28]; Karp (1972). -/
public theorem_wanted satDec_polyManyOneRed_longestCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestCircuitDec

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
