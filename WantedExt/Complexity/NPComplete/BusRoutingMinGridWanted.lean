/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BUS ROUTING (minimization, grid) is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982),
381-395, doi:10.1016/0196-6774(82)90032-3, comment to problem [1] BUS ROUTING (reference: Rock);
H. Rock, "Bus routing problems in acyclic networks", in J. R. Mühlbacher (ed.), Proc. 7th Conf.
on Graph Theoretic Concepts in Computer Science, C. Hanser Verlag, Vienna (1982), 99-113, as
cited by the column (Rock's paper was not available; the column records the result and its
attribution).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BusRoutingMinGridDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid

/-!
# BUS ROUTING (minimization, grid) is NP-complete

INSTANCE: an acyclic directed graph `G = (V, A)` that is a rectangular grid with all arcs directed
either south or east, `s` the northwest corner and `t` the southeast corner, a non-negative
integer weight `w(a)` for each arc `a` in the transitive closure `A*` of `A`, and a bound `B > 0`.
QUESTION: is there a path `P` in `G` from `s` to `t` such that, if `P*` is the transitive
closure of the arcs in `P`, `∑_{a ∈ P*} w(a) ≤ B`?

Johnson's column, comment to problem [1] BUS ROUTING: "Remains NP-complete even if `G` consists
of a rectangular grid, with `s` the northwest corner, `t` the southeast corner, and all arcs
directed either south or east. [...] If we want to minimize the number of passengers
accommodated we get a quite different problem, but it is still NP-complete for the grid", citing
Rock (1982), which was not available. The instance is BUS ROUTING's, restricted to the grid; the
question asks for total weight at most `B` instead of at least `B`. Membership in NP: the path is
a certificate, as for BUS ROUTING.

The instance, its well-formedness (`BusRouting.WellFormed`: an acyclic digraph, one weight for
each arc of `A*`, `0 < B`), paths (`DirectedTwoDisjointConnectingPaths.IsDirectedPath`) and the
weight `BusRouting.closureWeight` of `P*` are those of `BusRoutingWanted`. The grid has `h ≥ 1`
rows and `w ≥ 1` columns; the vertex in row `r` and column `c` (row `0` north, column `0` west)
is `r * w + c`, so `n = h * w`, `s = 0` and `t = h * w - 1`. The arcs are exactly the eastward
arcs `r * w + c → r * w + c + 1` (`c + 1 < w`) and the southward arcs
`r * w + c → (r + 1) * w + c` (`r + 1 < h`). The weights list one entry per pair of `A*`, so the
input size is at least `|A*|` and the grid is not succinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BUS ROUTING (minimization, grid) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted busRoutingMinGrid_mem_NP :
    busRoutingMinGridDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BUS ROUTING (minimization, grid).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), comment to problem
[1]; Rock (1982). -/
public theorem_wanted satDec_polyManyOneRed_busRoutingMinGrid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec busRoutingMinGridDec

end MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid
