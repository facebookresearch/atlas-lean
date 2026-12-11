/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DISCRETE TIME-COST TRADEOFF is NP-complete

Source:
P. De, E. J. Dunne, J. B. Ghosh, and C. E. Wells, "Complexity of the discrete time-cost
tradeoff problem for project networks", Operations Research 45 (1997), 302-306,
doi:10.1287/opre.45.2.302 (Section 2: the DTCT decision problem is strongly NP-hard, by a
reduction from EXACTLY-ONE-IN-THREE 3SAT).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff

/-!
# DISCRETE TIME-COST TRADEOFF is NP-complete

INSTANCE (De, Dunne, Ghosh, and Wells): a project network of `n` activities in activity-on-node
representation, with two dummy activities for the start and the finish of the project and the
nodes numbered so that a node's number is smaller than each of its successors; for each
activity `i` a list of `m(i)` alternatives, alternative `j` requiring `t(i, j)` time and
`c(i, j)` cost, integers with `t(i, k) < t(i, r)` and `c(i, k) > c(i, r)` whenever `k < r`; a
due date `d` and a budget `b`. QUESTION: is there a realization `σ` (a choice of one
alternative for every activity) whose early finish time `ct(σ)` is at most `d` and whose cost
`cc(σ)` (the sum of the chosen costs) is at most `b`?

The real activities are `0, …, n - 1` (the source's `1, …, n`), and the precedence arcs among
them are listed as pairs `(u, v)`, `u < v` (`u` precedes `v`). The dummy start precedes and the
dummy finish succeeds every activity, and both have the single alternative `⟨0, 0⟩` (as in the
source's Figure 1), so they are not listed. The early finish time `ct(σ)` is the completion
time of the finish node when every activity starts as soon as all its predecessors are
complete; it is at most `d` exactly when some start times `S v ≥ 0` with
`S u + t u ≤ S v` for every arc `(u, v)` give `S v + t v ≤ d` for every activity, since the
early start times are the least such start times (and are integers). Times and costs are
nonnegative integers. Binary encoding of all numbers (the source proves strong NP-hardness).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **DISCRETE TIME-COST TRADEOFF belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted discreteTimeCostTradeoff_mem_NP :
    discreteTimeCostTradeoffDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to DISCRETE TIME-COST TRADEOFF.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: De, Dunne, Ghosh, and Wells (1997). -/
public theorem_wanted satDec_polyManyOneRed_discreteTimeCostTradeoff :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec discreteTimeCostTradeoffDec

end MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
