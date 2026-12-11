/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MATCHING WITH CONFLICT PAIRS is NP-complete

Source:
A. Darmann, U. Pferschy, J. Schauer and G. J. Woeginger, "Paths, trees and matchings under
disjunctive constraints", Discrete Applied Mathematics 159 (2011), 1726-1735,
doi:10.1016/j.dam.2010.12.016.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

/-!
# MATCHING WITH CONFLICT PAIRS is NP-complete

The maximum matching problem under negative disjunctive constraints of Darmann, Pferschy,
Schauer and Woeginger (2011), in decision form. An instance is a graph `G = (V, E)`, a set of
conflict pairs of edges of `G` (a negative disjunctive constraint states that the two edges of
a pair cannot be contained simultaneously in a feasible solution; the pairs are the edges of
the conflict graph on `E`), and an integer `K`. The question is whether `G` has a matching with
at least `K` edges that contains no conflict pair.

Darmann et al. prove that the maximum matching problem is NP-hard already for conflict graphs
in which every connected component is a single edge; the stated problem allows any conflict
graph, so it contains that class. NP membership is immediate (a matching is a polynomial-size
certificate).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MATCHING WITH CONFLICT PAIRS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted matchingWithConflictPairs_mem_NP :
    matchingWithConflictPairsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MATCHING WITH CONFLICT PAIRS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Darmann, Pferschy, Schauer and Woeginger (2011). -/
public theorem_wanted satDec_polyManyOneRed_matchingWithConflictPairs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matchingWithConflictPairsDec

end MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs
