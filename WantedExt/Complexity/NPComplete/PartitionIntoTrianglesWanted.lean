/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO TRIANGLES is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARTITION INTO TRIANGLES;
D. G. Kirkpatrick and P. Hell, "On the complexity of general graph factor problems", SIAM
Journal on Computing 12 (1983), 601-609.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

/-!
# PARTITION INTO TRIANGLES is NP-complete

An undirected graph. The question is whether the vertices can be partitioned into triples, each
inducing a triangle (all three pairs adjacent).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partitionIntoTriangles_mem_NP :
    partitionIntoTrianglesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTITION INTO TRIANGLES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PARTITION INTO TRIANGLES; D. G. Kirkpatrick and P. Hell, "On the
complexity of general graph factor problems", SIAM Journal on Computing 12 (1983), 601-609. -/
public theorem_wanted satDec_polyManyOneRed_partitionIntoTriangles :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoTrianglesDec

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
