# K-FACILITY DISPERSION is NP-complete

The decision problem [K-FACILITY DISPERSION](k-facility-dispersion-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-FACILITY DISPERSION belongs to NP](k-facility-dispersion-mem-np.md), and [SAT reduces to K-FACILITY DISPERSION](sat-dec-poly-many-one-red-k-facility-dis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K Facility Dispersion Dec](k-facility-dispersion-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-FACILITY DISPERSION belongs to NP](k-facility-dispersion-mem-np.md)
- [SAT reduces to K-FACILITY DISPERSION](sat-dec-poly-many-one-red-k-facility-dis.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM K-FACILITY DISPERSION.
- S. S. Ravi, D. J. Rosenkrantz, and G. K. Tayi, "Heuristic and special case algorithms for dispersion problems", Operations Research 42 (1994), 299-310, doi:10.1287/opre.42.2.299.
