# MULTIPLE-DEPOT VEHICLE SCHEDULING is NP-complete

The decision problem MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP](multiple-depot-vehicle-scheduling-mem-np.md), and [SAT reduces to MULTIPLE-DEPOT VEHICLE SCHEDULING](sat-dec-poly-many-one-red-multiple-depot.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTIPLE-DEPOT VEHICLE SCHEDULING as a decision problem](multiple-depot-vehicle-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP](multiple-depot-vehicle-scheduling-mem-np.md)
- [SAT reduces to MULTIPLE-DEPOT VEHICLE SCHEDULING](sat-dec-poly-many-one-red-multiple-depot.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. A. Bertossi, P. Carraresi and G. Gallo, "On some matching problems arising in vehicle scheduling models", Networks 17 (1987), 271-281, doi:10.1002/net.3230170303.
- E. F. Olariu and C. Frăsinaru, "Multiple-depot vehicle scheduling problem heuristics", arXiv:2004.14951 (2020), Section 1.
