/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPLE-DEPOT VEHICLE SCHEDULING is NP-complete

Source:
A. A. Bertossi, P. Carraresi and G. Gallo, "On some matching problems arising in vehicle
scheduling models", Networks 17 (1987), 271-281, doi:10.1002/net.3230170303;
E. F. Olariu and C. Frăsinaru, "Multiple-depot vehicle scheduling problem heuristics",
arXiv:2004.14951 (2020), Section 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

/-!
# MULTIPLE-DEPOT VEHICLE SCHEDULING is NP-complete

INSTANCE: trips `T_0, …, T_{n-1}`, trip `T_i` with starting time `σ_i` and ending time
`τ_i > σ_i`; the time `θ_{ij}` a vehicle needs from the end location of `T_i` to the start
location of `T_j`; the cost `c_{ij}` of a vehicle performing `T_j` right after `T_i`;
`m ≥ 2` depots, depot `D_d` with `r_d` available vehicles, a pull-out cost `o_{di}` from
`D_d` to trip `T_i` and a pull-in cost `e_{id}` from `T_i` back to `D_d`; and a bound `B`.
QUESTION: can the trips be partitioned into vehicle schedules, each a nonempty sequence of
trips in which every two consecutive trips `T_i, T_j` form a feasible pair
(`τ_i + θ_{ij} ≤ σ_j`), each starting and ending its duty at one depot, using at most `r_d`
vehicles of every depot `D_d`, with total cost (pull-out, consecutive-trip and pull-in costs)
at most `B`?

The model is the multiple-depot vehicle scheduling problem (MDVSP) as defined by Olariu and
Frăsinaru, Section 1, who record that it is NP-hard when there are at least two depots
(Bertossi, Carraresi and Gallo); with one depot it is polynomial, so `m ≥ 2` is part of the
instance class. Trips take positive time, so every feasible pair `T_i, T_j` has `σ_i < σ_j`
and vehicle schedules follow the timetable. A list of vehicle schedules, each tagged with its
depot, is a certificate checkable in polynomial time. Trips and depots are numbered from `0`
below; all numbers use the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted multipleDepotVehicleScheduling_mem_NP :
    multipleDepotVehicleSchedulingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MULTIPLE-DEPOT VEHICLE SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi, Carraresi and Gallo (1987); Olariu and Frăsinaru
(2020). -/
public theorem_wanted satDec_polyManyOneRed_multipleDepotVehicleScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleDepotVehicleSchedulingDec

end MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling
