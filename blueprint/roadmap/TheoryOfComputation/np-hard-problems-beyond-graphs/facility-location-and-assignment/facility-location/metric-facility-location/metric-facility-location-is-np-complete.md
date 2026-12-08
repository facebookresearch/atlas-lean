# METRIC FACILITY LOCATION is NP-complete

The decision problem [METRIC FACILITY LOCATION](metric-facility-location-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC FACILITY LOCATION belongs to NP](metric-facility-location-mem-np.md), and [SAT reduces to METRIC FACILITY LOCATION](sat-dec-poly-many-one-red-metric-facilit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Facility Location Dec](metric-facility-location-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC FACILITY LOCATION belongs to NP](metric-facility-location-mem-np.md)
- [SAT reduces to METRIC FACILITY LOCATION](sat-dec-poly-many-one-red-metric-facilit.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Guha and S. Khuller, "Greedy strikes back: improved facility location algorithms", J. Algorithms 31 (1999), 228-248, doi:10.1006/jagm.1998.0993 (the metric uncapacitated facility location problem, proved max SNP-hard).
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM FACILITY LOCATION (the same instance; its printed objective differs, see below).
