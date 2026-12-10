/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH GRUNDY NUMBERING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56] GRAPH GRUNDY NUMBERING;
J. van Leeuwen, "Having a Grundy-numbering is NP-complete", Report No. 207, Computer Science
Department, Pennsylvania State University (1976);
A. S. Fraenkel, "Planar kernel and Grundy with d ≤ 3, d_out ≤ 2, d_in ≤ 2 are NP-complete",
Discrete Applied Mathematics 3 (1981), 257-262, doi:10.1016/0166-218X(81)90003-2.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

/-!
# GRAPH GRUNDY NUMBERING is NP-complete

Given a directed graph `G = (V, A)`, is there a function `f : V → {0, 1, 2, …}` such that, for
each `v ∈ V`, `f(v)` is the least non-negative integer not contained in the set
`{f(u) : (v, u) ∈ A}`?

The digraph has vertices `Fin n` and is given by its arc list; it is finite, with no loops
and no multiple arcs (`WellFormed`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GRAPH GRUNDY NUMBERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted graphGrundyNumbering_mem_NP :
    graphGrundyNumberingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH GRUNDY NUMBERING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT56]; van Leeuwen (1976);
Fraenkel (1981). -/
public theorem_wanted satDec_polyManyOneRed_graphGrundyNumbering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphGrundyNumberingDec

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
