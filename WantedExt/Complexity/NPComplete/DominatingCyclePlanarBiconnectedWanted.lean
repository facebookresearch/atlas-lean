/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DOMINATING CYCLE on planar 2-connected graphs is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160,
doi:10.1016/0196-6774(84)90045-2, Section 3 (the DOMINATING SET [GT2] variant whose dominating
set must form a cycle: "NP-complete for planar 2-connected graphs, but solvable in polynomial
time for outerplanar graphs"), crediting
A. Proskurowski and M. M. Sysło, "Minimum dominating cycles in outerplanar graphs", Internat. J.
Comput. Inform. Sci. 10 (1981), 127-139, doi:10.1007/BF00977745 (not available);
H. Eto, H. Kawahara, E. Miyano and N. Nonoue, "Complexity of the minimum single dominating cycle
problem for graph classes", IEICE Trans. Inf. & Syst. E101-D (2018), 574-581,
doi:10.1587/transinf.2017FCP0007, Section 1 (the definition, and the hardness on planar graphs
attributed to Proskurowski and Sysło).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-!
# DOMINATING CYCLE on planar 2-connected graphs is NP-complete

INSTANCE: a planar 2-connected graph `G = (V, E)` and a positive integer `K`.
QUESTION: does `G` have a cycle `C` with at most `K` vertices whose vertex set dominates `G`,
i.e., every vertex of `G` lies on `C` or is adjacent to a vertex of `C`?

A dominating cycle is a cycle `C` with `V(G) = V(C) ∪ N(V(C))` (Eto, Kawahara, Miyano and Nonoue,
following Proskurowski and Sysło); the decision version asks for one with at most `K` vertices.
Johnson's column describes the same variant as the dominating set being "required to induce a
cycle"; the cycle need not be an induced subgraph, as in the definition above.

The instance, its graph and the simple-edge-list well-formedness are those of
`CSLibExt.Complexity.NPComplete.DominatingSetDefs` ([GT2]): vertices `Fin n`, a list of
distinct undirected edges without loops or repeated pairs, and the bound `K`. Planarity is the
repository's `SimpleGraph.IsPlanar` (a crossing-free straight-line drawing, which by Fáry's
theorem exists exactly for planar graphs), 2-connectivity the shared MathlibExt predicate
`SimpleGraph.IsVertexConnected 2` (more than two vertices, and connected after deleting any one
vertex), a cycle the MathlibExt structure `SimpleGraph.Cycle` (a closed walk with Mathlib's
`Walk.IsCycle`), and domination the MathlibExt predicate `SimpleGraph.IsDominating`. A cycle's
number of vertices is its length (`SimpleGraph.Cycle.length`, its number of edges), and its
vertex set is the support of its walk.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DOMINATING CYCLE on planar 2-connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted dominatingCyclePlanarBiconnected_mem_NP :
    dominatingCyclePlanarBiconnectedDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DOMINATING CYCLE on planar 2-connected graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1984), DOMINATING SET [GT2]; Proskurowski and
Sysło (1981); Eto, Kawahara, Miyano and Nonoue (2018). -/
public theorem_wanted satDec_polyManyOneRed_dominatingCyclePlanarBiconnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingCyclePlanarBiconnectedDec

end MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected
