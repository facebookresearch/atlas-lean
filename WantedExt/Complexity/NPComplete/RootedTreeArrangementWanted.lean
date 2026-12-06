/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ROOTED TREE ARRANGEMENT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT45] ROOTED TREE
ARRANGEMENT (transformation from OPTIMAL LINEAR ARRANGEMENT);
F. Gavril, "Some NP-complete problems on graphs", Proceedings of the 11th
Conference on Information Sciences and Systems, Johns Hopkins University,
Baltimore (1977), 91-95.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

/-!
# ROOTED TREE ARRANGEMENT is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K`.
QUESTION: is there a rooted tree `T = (U, F)`, with `|U| = |V|`, and a one-to-one function
`f : V → U` such that for every edge `{u, v} ∈ E` there is a simple path from the root that
includes both `f(u)` and `f(v)`, and such that, if `d(x, y)` is the number of edges on the path
from `x` to `y` in `T`, then `∑_{{u, v} ∈ E} d(f(u), f(v)) ≤ K`?

The tree is a Mathlib `SimpleGraph.IsTree` on `U = Fin |V|` (any tree on a set of size `|V|`
is isomorphic to one on `Fin |V|`) with a chosen root `r`. A simple path from the root is a
`SimpleGraph.Walk` from `r` that `IsPath`. In a tree the path between two vertices is unique,
so `d(x, y)` is `T.dist x y`. The sum runs over Mathlib's edge set of `G`, each edge `{u, v}`
contributing `d(f(u), f(v))` (well defined because `dist` is symmetric). A rooted tree has a
root, so the graph with no vertices is a no-instance.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- **ROOTED TREE ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted rootedTreeArrangement_mem_NP :
    rootedTreeArrangementDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to ROOTED TREE ARRANGEMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT45]; Gavril (1977). -/
public theorem_wanted satDec_polyManyOneRed_rootedTreeArrangement :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rootedTreeArrangementDec

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
