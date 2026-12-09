/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CAPACITATED VEHICLE ROUTING ON TREES is NP-complete

Source:
M. Labbé, G. Laporte and H. Mercure, "Capacitated vehicle routing on trees", Operations
Research 39 (1991), 616-622, doi:10.1287/opre.39.4.616.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees

/-!
# CAPACITATED VEHICLE ROUTING ON TREES is NP-complete

The problem TCVRP of Labbé, Laporte and Mercure (1991): `T = (V, E)` is a tree with
nonnegative weights associated with each of its vertices, and nonnegative integer edge lengths.
A fleet of vehicles of capacity `Q` is located at the depot, vertex `0` (the source's `v₁`).
Vehicle collection routes start and end at the depot, such that the weight associated with any
given vertex is collected by exactly one vehicle, and the sum of all weights collected by a
vehicle does not exceed `Q`; the objective is a linear combination `α · (number of vehicles) +
β · (total distance traveled)`. The decision form asks, for nonnegative integers `α`, `β` and a
bound `B`, whether some set of routes has objective at most `B`. All numbers are in binary
encoding. Labbé, Laporte and Mercure show that the TCVRP is NP-hard; the coefficients are part
of the instance here, so the stated problem contains every fixed choice of `α` and `β`.

A route is a closed walk at the depot in the tree. Each vertex of positive weight is assigned
to exactly one route, which must visit it (other routes may pass through it without collecting
it); vertices of weight `0` need no collection. The length of a route is the sum of the lengths
of the edges it traverses, with multiplicity.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **CAPACITATED VEHICLE ROUTING ON TREES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted capacitatedVehicleRoutingTrees_mem_NP :
    capacitatedVehicleRoutingTreesDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CAPACITATED VEHICLE ROUTING ON TREES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Labbé, Laporte and Mercure (1991). -/
public theorem_wanted satDec_polyManyOneRed_capacitatedVehicleRoutingTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec capacitatedVehicleRoutingTreesDec

end MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
