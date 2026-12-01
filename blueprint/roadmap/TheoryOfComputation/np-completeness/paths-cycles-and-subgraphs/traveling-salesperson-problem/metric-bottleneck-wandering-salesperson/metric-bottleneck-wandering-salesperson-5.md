# METRIC BOTTLENECK WANDERING SALESPERSON is NP-complete

The decision problem [METRIC BOTTLENECK WANDERING SALESPERSON](metric-bottleneck-wandering-salesperson-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP](metric-bottleneck-wandering-salesperson-4.md), and [SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON](sat-dec-poly-many-one-red-metric-bottlen.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Bottleneck Wandering Salesperson Dec](metric-bottleneck-wandering-salesperson-3.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP](metric-bottleneck-wandering-salesperson-4.md)
- [SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON](sat-dec-poly-many-one-red-metric-bottlen.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM METRIC BOTTLENECK WANDERING SALESPERSON PROBLEM; Hochbaum and Shmoys (1986). The special case with distances 1 and 2 is Garey and Johnson (1979), [GT39].
