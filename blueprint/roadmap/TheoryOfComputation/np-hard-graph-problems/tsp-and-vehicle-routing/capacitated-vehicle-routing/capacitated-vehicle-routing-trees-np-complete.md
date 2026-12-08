# CAPACITATED VEHICLE ROUTING ON TREES is NP-complete

The decision problem CAPACITATED VEHICLE ROUTING ON TREES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CAPACITATED VEHICLE ROUTING ON TREES belongs to NP](capacitated-vehicle-routing-trees-mem-np.md), and [SAT reduces to CAPACITATED VEHICLE ROUTING ON TREES](sat-dec-poly-many-one-red-capacitated-ve.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CAPACITATED VEHICLE ROUTING ON TREES as a decision problem](capacitated-vehicle-routing-trees-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CAPACITATED VEHICLE ROUTING ON TREES belongs to NP](capacitated-vehicle-routing-trees-mem-np.md)
- [SAT reduces to CAPACITATED VEHICLE ROUTING ON TREES](sat-dec-poly-many-one-red-capacitated-ve.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Labbé, G. Laporte and H. Mercure, "Capacitated vehicle routing on trees", Operations Research 39 (1991), 616-622, doi:10.1287/opre.39.4.616.
