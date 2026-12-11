/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PARTITION INTO PATHS OF LENGTH 2 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARTITION INTO PATHS; M.
E. Dyer and A. M. Frieze, "On the complexity of partitioning graphs into connected subgraphs",
Discrete Applied Mathematics 10 (1985), 139-153.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

/-!
# PARTITION INTO PATHS OF LENGTH 2 is NP-complete

An undirected graph. The question is whether the vertices can be partitioned into triples, each
containing a path on three vertices: two consecutive edges of the triple. The path need not be
induced: a triangle triple qualifies, using two of its three edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **PARTITION INTO PATHS OF LENGTH 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted partitionIntoP3s_mem_NP :
    partitionIntoP3sDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PARTITION INTO PATHS OF LENGTH 2.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PARTITION INTO PATHS; M. E. Dyer and A. M. Frieze, "On the complexity of
partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153. -/
public theorem_wanted satDec_polyManyOneRed_partitionIntoP3s :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoP3sDec

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
