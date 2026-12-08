# K-FACILITY LOCATION is NP-complete

The decision problem [K-FACILITY LOCATION](k-facility-location-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-FACILITY LOCATION belongs to NP](k-facility-location-mem-np.md), and [SAT reduces to K-FACILITY LOCATION](sat-dec-poly-many-one-red-k-facility-loc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K Facility Location Dec](k-facility-location-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-FACILITY LOCATION belongs to NP](k-facility-location-mem-np.md)
- [SAT reduces to K-FACILITY LOCATION](sat-dec-poly-many-one-red-k-facility-loc.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM K-FACILITY LOCATION.
- G. Cornuéjols, M. L. Fisher, and G. L. Nemhauser, "Location of bank accounts to optimize float: an analytic study of exact and approximate algorithms", Management Science 23 (1977), 789-810, doi:10.1287/mnsc.23.8.789.
