# DISCRETE TIME-COST TRADEOFF is NP-complete

The decision problem [DISCRETE TIME-COST TRADEOFF](discrete-time-cost-tradeoff-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISCRETE TIME-COST TRADEOFF belongs to NP](discrete-time-cost-tradeoff-mem-np.md), and [SAT reduces to DISCRETE TIME-COST TRADEOFF](sat-dec-poly-many-one-red-discrete-time.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Discrete Time Cost Tradeoff Dec](discrete-time-cost-tradeoff-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISCRETE TIME-COST TRADEOFF belongs to NP](discrete-time-cost-tradeoff-mem-np.md)
- [SAT reduces to DISCRETE TIME-COST TRADEOFF](sat-dec-poly-many-one-red-discrete-time.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. De, E. J. Dunne, J. B. Ghosh, and C. E. Wells, "Complexity of the discrete time-cost tradeoff problem for project networks", Operations Research 45 (1997), 302-306, doi:10.1287/opre.45.2.302 (Section 2: the DTCT decision problem is strongly NP-hard, by a reduction from EXACTLY-ONE-IN-THREE 3SAT).
