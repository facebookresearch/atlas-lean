/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# METRIC FACILITY LOCATION is NP-complete

Source:
S. Guha and S. Khuller, "Greedy strikes back: improved facility location algorithms",
J. Algorithms 31 (1999), 228-248, doi:10.1006/jagm.1998.0993 (the metric uncapacitated facility
location problem, proved max SNP-hard);
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
problem MINIMUM FACILITY LOCATION (the same instance; its printed objective differs, see
below).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MetricFacilityLocationDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

/-!
# METRIC FACILITY LOCATION is NP-complete

INSTANCE: a complete graph `G = (V, E)` with costs `c(vᵢ, vⱼ) ∈ ℕ` that are symmetric and satisfy
the triangle inequality, a set `F ⊆ V` of locations where a facility may be built, for each
`v ∈ F` a cost `f(v) ∈ ℕ` of building a facility at `v`, for each location `v ∈ V` a demand
`d(v) ∈ ℕ`, and a positive integer `K`.
QUESTION: is there a set `F' ⊆ F` of locations at which to build facilities such that
`∑_{u ∈ F'} f(u) + ∑_{v ∈ V} d(v) · min_{u ∈ F'} c(u, v) ≤ K`?

This is the decision version of the metric uncapacitated facility location problem as defined
by Guha and Khuller, who prove it max SNP-hard: every location's demand is served by a built
facility, at the cost of the connection times the demand, and each location is served from a
cheapest built facility. The Crescenzi-Kann compendium lists the problem as MINIMUM FACILITY
LOCATION with the same instance, but prints the service cost as
`∑_{u ∈ F'} ∑_{v ∈ V} d(v) · c(u, v)`, which charges every location to every built facility; the
statement follows Guha and Khuller's minimum, not that printed sum. Choosing for each location a
built facility serving it, with the cost bound, is the same as the bound with the minimum, since
serving each location from its cheapest built facility only lowers the cost. The bound is a
positive integer, following the Garey-Johnson convention.

Locations are `0, …, n - 1`; the costs are an `n × n` matrix, symmetric, satisfying the triangle
inequality, and zero exactly on the diagonal (a facility serves its own location at no connection
cost, and distinct locations are at positive cost), as in
`WantedExt.Complexity.NPComplete.MetricKCenterWanted`.
The candidate locations come with their building costs as a list of pairs `(v, f(v))` with
distinct `v`; the facilities built are a sublist of it. A list `a` names, for each location `v`,
the location `a(v)` of the built facility serving it. This is the metric special case, with
demands, of `WantedExt.Complexity.NPComplete.FacilityLocationWanted`, which allows arbitrary
client-facility costs.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances. Costs, demands and the bound use
the canonical binary encoding.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **METRIC FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted metricFacilityLocation_mem_NP :
    metricFacilityLocationDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to METRIC FACILITY LOCATION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Guha and Khuller (1999); Crescenzi and Kann, MINIMUM
FACILITY LOCATION. -/
public theorem_wanted satDec_polyManyOneRed_metricFacilityLocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricFacilityLocationDec

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
