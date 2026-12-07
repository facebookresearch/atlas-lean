/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INTERVAL GRAPH COMPLETION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT35] INTERVAL GRAPH
COMPLETION (credited there to unpublished work of Garey, Gavril, and Johnson);
K. Yamaguchi, T. Araki, and T. Kashiwabara, "NP-completeness of interval graph
completion from a path graph", Electronics and Communications in Japan, Part III
78(6) (1995), 95-102, doi:10.1002/ecjc.4430780610 (NP-complete already when the
input graph is a path graph);
Y. Villanger, P. Heggernes, C. Paul, and J. A. Telle, "Interval completion is
fixed parameter tractable", SIAM Journal on Computing 38(5) (2009), 2007-2020,
doi:10.1137/070710913 (records the problem as NP-complete, citing [GT35]).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

/-!
# INTERVAL GRAPH COMPLETION is NP-complete

INSTANCE: a graph `G = (V, E)` and a positive integer `K`. QUESTION: is there a superset `E'`
containing `E` such that `|E' - E| ≤ K` and the graph `G' = (V, E')` is an interval graph?

An interval graph is the intersection graph of a family of intervals on the real line: each
vertex `v` is assigned a closed interval `[l v, r v]` (`l v ≤ r v`), and two distinct vertices are
adjacent exactly when their intervals intersect (`IsIntervalGraph`). The supergraph `G'` is a
`SimpleGraph` `H` on the same vertices with `G ≤ H`, and `|E' - E|` is the number of edges of
`H` that are not edges of `G` (`Set.ncard` of the difference of the edge sets).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **INTERVAL GRAPH COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted intervalGraphCompletion_mem_NP :
    intervalGraphCompletionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to INTERVAL GRAPH COMPLETION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT35]; Yamaguchi, Araki, and
Kashiwabara (1995); Villanger, Heggernes, Paul, and Telle (2009). -/
public theorem_wanted satDec_polyManyOneRed_intervalGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec intervalGraphCompletionDec

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
