/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM QUADRATIC ASSIGNMENT is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, MAXIMUM
QUADRATIC ASSIGNMENT;
E. M. Arkin, R. Hassin and M. Sviridenko, "Approximating the maximum quadratic assignment
problem", Information Processing Letters 77 (2001), 13-16,
doi:10.1016/S0020-0190(00)00151-4.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumQuadraticAssignmentDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment

/-!
# MAXIMUM QUADRATIC ASSIGNMENT is NP-complete

INSTANCE: nonnegative symmetric `n × n` matrices `A = (a_{k,l})` and `B = (b_{i,j})`, and a
positive integer `K`. QUESTION: is there a permutation `π : [1..n] → [1..n]` such that
`∑_{i ≠ j} a_{π(i),π(j)} b_{i,j} ≥ K`?

This is the decision version of Crescenzi and Kann's MAXIMUM QUADRATIC ASSIGNMENT.
Arkin, Hassin and Sviridenko (Section 1) state that the problem, which in their version also
has a linear term `∑_i c_{i,π(i)}`, is NP-hard; the version here is theirs with `C = 0`, which
contains their special case MAX DISPERSION (`A` a clique on `p` vertices plus `n - p` isolated
vertices, Section 2): with `B` the adjacency matrix of a graph `G`, the measure is at least
`p (p - 1)` iff `G` has a clique on `p` vertices. Membership in NP: `π` is a certificate.

Indices are `0, ..., n - 1`. The instance has the shape of
`QuadraticAssignment.QuadraticAssignmentInstance`, and `WellFormed` extends that module's
well-formedness (both matrices are `n × n`) with symmetry and `0 < K`. Entries are natural
numbers, so the matrices are nonnegative. As there, a permutation is a list `perm` that is a
permutation of `[0, ..., n - 1]`, read as `π(i) = perm[i]`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MAXIMUM QUADRATIC ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted maximumQuadraticAssignment_mem_NP :
    maximumQuadraticAssignmentDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM QUADRATIC ASSIGNMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM QUADRATIC ASSIGNMENT; Arkin,
Hassin and Sviridenko (2001). -/
public theorem_wanted satDec_polyManyOneRed_maximumQuadraticAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumQuadraticAssignmentDec

end MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment
