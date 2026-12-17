/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), p. 190, problem [GT2] DOMINATING SET,
comment: "Remains NP-complete for planar graphs with maximum vertex degree 3" [Garey and
Johnson, unpublished];
I. E. Zverovich and O. I. Zverovich, "Independent domination in hereditary classes",
Theoretical Computer Science 352 (2006), 215-225, doi:10.1016/j.tcs.2005.10.049;
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_529`
((C_4,C_5,C_6,C_7,C_8,H,X_85,triangle)-free ∩ K_1,4-free), problem Domination: NP-complete
(Zverovich and Zverovich 2006); small graphs `H` and `X_85` as defined at
https://www.graphclasses.org/smallgraphs.html.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14FreeDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-!
# DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs

INSTANCE: a graph `G = (V, E)` with no induced subgraph isomorphic to a cycle `C_k`,
`3 ≤ k ≤ 8` (`C_3` is the triangle), to the star `K_1,4`, or to either of the trees `H` and
`X_85` below, and a positive integer `K ≤ |V|`.
QUESTION: is there a dominating set of size `K` or less for `G`, i.e. a subset `V' ⊆ V` with
`|V'| ≤ K` such that every vertex of `V - V'` is adjacent to a vertex of `V'`?

This is DOMINATING SET on the ISGCI class `gc_529`. ISGCI's small graphs are
`H` (graph6 `EgSG`): vertices `0, …, 5`, edges `01, 12, 14, 34, 45` (two adjacent vertices of
degree `3`, each with two further neighbours), and
`X_85` (graph6 `FhD?_`): vertices `0, …, 6`, edges `01, 12, 23, 34, 15, 36` (a path on five
vertices with a pendant vertex at its second and at its fourth vertex).
"`X`-free" means no induced subgraph isomorphic to `X`, which is Mathlib's
`SimpleGraph.IsIndContained` (an induced embedding); cycles are Mathlib's `SimpleGraph.cycleGraph`
and the star is `completeBipartiteGraph (Fin 1) (Fin 4)`.

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.DominatingSetDefs` ([GT2]: a simple graph on `Fin n` given by
an edge list, and the bound `K`). The restriction adds `0 < K ≤ |V|` ([GT2]'s instance class)
and the class.

Garey and Johnson record DOMINATING SET as NP-complete on planar graphs of maximum degree `3`.
Replacing every edge by a path with three inner vertices raises the domination number by exactly
the number of edges and yields a graph in this class: every cycle length is multiplied by `4`, so
there is no cycle of length at most `8`; degrees stay at most `3`, so there is no induced
`K_1,4`; and the vertices of degree `3` are original vertices, pairwise at distance at least `4`,
while `H` and `X_85` have two vertices of degree `3` at distance `1` and `2`. ISGCI records the
NP-completeness of this class with the citation Zverovich and Zverovich (2006).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩ K_1,4-free graphs
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem_wanted dominatingSetGirthNineHX85K14Free_mem_NP :
    dominatingSetGirthNineHX85K14FreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DOMINATING SET on (C_4, C_5, C_6, C_7, C_8, H, X_85, triangle)-free ∩
K_1,4-free graphs.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: per ISGCI, class gc_529 ((C4,C5,C6,C7,C8,H,X85,triangle)-free
∩ K1,4-free), Domination is NP-complete (ISGCI class reference: Zverovich and Zverovich (2006)). -/
public theorem_wanted satDec_polyManyOneRed_dominatingSetGirthNineHX85K14Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetGirthNineHX85K14FreeDec

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGirthNineHX85K14Free
