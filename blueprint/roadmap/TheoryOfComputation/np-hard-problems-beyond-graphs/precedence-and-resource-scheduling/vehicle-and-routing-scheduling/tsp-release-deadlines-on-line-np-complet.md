# TSP WITH RELEASE TIMES AND DEADLINES ON A LINE is NP-complete

The decision problem TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP](tsp-release-deadlines-on-line-mem-np.md), and [SAT reduces to TSP WITH RELEASE TIMES AND DEADLINES ON A LINE](sat-dec-poly-many-one-red-tsp-release-de.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TSP WITH RELEASE TIMES AND DEADLINES ON A LINE as a decision problem](tsp-release-deadlines-on-line-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TSP WITH RELEASE TIMES AND DEADLINES ON A LINE belongs to NP](tsp-release-deadlines-on-line-mem-np.md)
- [SAT reduces to TSP WITH RELEASE TIMES AND DEADLINES ON A LINE](sat-dec-poly-many-one-red-tsp-release-de.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. N. Tsitsiklis, "Special cases of traveling salesman and repairman problems with time windows", Networks 22(3) (1992), 263-282, doi:10.1002/net.3230220305, Theorem 2.
