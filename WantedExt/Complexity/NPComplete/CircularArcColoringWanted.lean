/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH K-COLORABILITY of circular-arc graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment:
NP-complete for circular arc graphs, even given their representation as families of arcs);
M. R. Garey, D. S. Johnson, G. L. Miller and C. H. Papadimitriou, "The complexity of coloring
circular arcs and chords", SIAM Journal on Algebraic and Discrete Methods 1(2) (1980), 216-227,
doi:10.1137/0601025.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircularArcColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

/-!
# GRAPH K-COLORABILITY of circular-arc graphs is NP-complete

An instance is a finite family of arcs on a circle, which represents its intersection graph
(one vertex per arc, two vertices adjacent when their arcs meet), and a positive integer
`K ≤ |V|`. The question is whether the intersection graph is `K`-colorable: can the arcs be
colored with `K` colors so that intersecting arcs get different colors? Garey, Johnson, Miller
and Papadimitriou (1980) proved this NP-complete; for each fixed `K` it is polynomial.

Arcs are closed and their endpoints are among `L` points `0, …, L - 1` placed in clockwise
order on the circle; every finite family of closed arcs can be put in this form without
changing which arcs meet, by numbering the distinct endpoints in clockwise order. The arc
`(a, b)` runs clockwise from `a` to `b`: it contains the points `a, a + 1, …, b` when `a ≤ b`,
and wraps through `L - 1` and `0` when `b < a`. Two closed arcs with endpoints among the points
meet if and only if they share one of the points. The family is a list, so two vertices may
carry the same arc.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GRAPH K-COLORABILITY of circular-arc graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted circularArcColoring_mem_NP :
    circularArcColoringDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH K-COLORABILITY of circular-arc graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Garey, Johnson, Miller and
Papadimitriou (1980). -/
public theorem_wanted satDec_polyManyOneRed_circularArcColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularArcColoringDec

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
