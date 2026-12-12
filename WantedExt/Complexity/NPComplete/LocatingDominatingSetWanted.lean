/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LOCATING-DOMINATING SET is NP-complete

Source:
I. Charon, O. Hudry and A. Lobstein, "Minimizing the size of an identifying or
locating-dominating code in a graph is NP-hard", Theoretical Computer Science 290(3) (2003),
2109-2120, doi:10.1016/S0304-3975(02)00536-4;
M. R. Cappelle, G. C. M. Gomes and V. F. dos Santos, "Parameterized algorithms for
locating-dominating sets", arXiv:2011.14849 (2020), Section 1 (the problem as stated here, and
its NP-completeness, already for bipartite graphs, credited to Charon, Hudry and Lobstein).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LocatingDominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

/-!
# LOCATING-DOMINATING SET is NP-complete

INSTANCE: a graph `G = (V, E)` and an integer `d`.
QUESTION: does `G` admit a locating-dominating set of size at most `d`, that is, a set
`S ⊆ V` that is dominating (every vertex is in `S` or adjacent to a vertex of `S`) and such
that `N_S(u) ≠ N_S(v)` for every pair of distinct vertices `u, v ∈ V \ S`, where
`N_S(u) = N(u) ∩ S`?

Domination is `SimpleGraph.IsDominating` from `MathlibExt.Combinatorics.SimpleGraph.Domination`,
and `N(u)` is Mathlib's `SimpleGraph.neighborSet`. The bound `d` uses the canonical binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **LOCATING-DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted locatingDominatingSet_mem_NP :
    locatingDominatingSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LOCATING-DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Charon, Hudry and Lobstein (2003). -/
public theorem_wanted satDec_polyManyOneRed_locatingDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec locatingDominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
