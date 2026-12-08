/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# METRIC TRAVELING K-SALESPERSON is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), MINIMUM METRIC TRAVELING K-SALESPERSON PROBLEM (decision version);
G. N. Frederickson, M. S. Hecht, and C. E. Kim, "Approximation algorithms for some routing
problems", SIAM Journal on Computing 7 (1978), 178-193, doi:10.1137/0207017 (the k-person
min-max tour problem);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND22] TRAVELING SALESMAN (NP-complete with
distances in `{1, 2}`, which satisfy the triangle inequality).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MetricTravelingKSalespersonDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson

open TravelingRepairman (TravelingRepairmanInstance routeLength)

/-!
# METRIC TRAVELING K-SALESPERSON is NP-complete

INSTANCE: a set `C` of `m` cities with an initial city `s ∈ C`, a distance `d(cᵢ, cⱼ) ∈ ℤ⁺` for
each pair of distinct cities, satisfying the triangle inequality, a positive integer `k` of
salespersons, and a positive integer bound `K`. QUESTION: is there a collection of `k` subtours,
each a closed tour that starts and ends at `s`, such that every city lies on at least one
subtour and every subtour has length at most `K`?

This is the decision version of the compendium's MINIMUM METRIC TRAVELING K-SALESPERSON PROBLEM
(measure: the maximum length of the `k` subtours), the min-max `k`-person traveling salesman problem
of Frederickson, Hecht, and Kim (1978), who list it among NP-complete routing problems. With `k = 1`
it is the metric traveling salesman problem, NP-complete by Garey and Johnson [ND22] already with
distances in `{1, 2}`; that is the reduction behind the theorem.

The metric part of the instance (an `m × m` distance matrix with zero diagonal, symmetric,
satisfying the triangle inequality, and `s < m`) is checked by `TravelingRepairmanWanted`'s
`WellFormed`, and its `routeLength` is reused; as in `MetricTravelingSalespersonWanted`,
distances between distinct cities and the bound are positive, and so is `k`. A subtour is listed
as the distinct cities it visits, starting with `s`; its length is that of the closed route back
to `s` (the subtour `[s]` has length `0`). With the triangle inequality, revisiting a city never
shortens a subtour, so distinct cities suffice. The collection has at most `k` subtours: padding
with `[s]` makes "at most" and "exactly" agree, and it keeps certificates short when `k` is
large (`k` is written in binary). Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **METRIC TRAVELING K-SALESPERSON belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted metricTravelingKSalesperson_mem_NP :
    metricTravelingKSalespersonDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to METRIC TRAVELING K-SALESPERSON.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM METRIC TRAVELING K-SALESPERSON
PROBLEM; Frederickson, Hecht, and Kim (1978); Garey and Johnson (1979), [ND22]. -/
public theorem_wanted satDec_polyManyOneRed_metricTravelingKSalesperson :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricTravelingKSalespersonDec

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson
