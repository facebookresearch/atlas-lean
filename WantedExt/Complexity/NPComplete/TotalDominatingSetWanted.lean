/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOTAL DOMINATING SET is NP-complete

Source:
E. J. Cockayne, R. M. Dawes, and S. T. Hedetniemi, "Total domination in graphs", Networks 10
(1980), 211-219; R. Laskar, J. Pfaff, S. M. Hedetniemi, and S. T. Hedetniemi, "On the
algorithmic complexity of total domination", SIAM Journal on Algebraic and Discrete Methods 5
(1984), 420-425.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

/-!
# TOTAL DOMINATING SET is NP-complete

An undirected graph and a bound `K`. The question is whether some set `S` of at most `K`
vertices totally dominates the graph: every vertex, including those in `S`, has a neighbor in
`S` (open-neighborhood domination). An isolated vertex makes the instance a no-instance.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TOTAL DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted totalDominatingSet_mem_NP :
    totalDominatingSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOTAL DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: E. J. Cockayne, R. M. Dawes, and S. T. Hedetniemi, "Total
domination in graphs", Networks 10 (1980), 211-219; R. Laskar, J. Pfaff, S. M. Hedetniemi, and S.
T. Hedetniemi, "On the algorithmic complexity of total domination", SIAM Journal on Algebraic and
Discrete Methods 5 (1984), 420-425. -/
public theorem_wanted satDec_polyManyOneRed_totalDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalDominatingSetDec

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
