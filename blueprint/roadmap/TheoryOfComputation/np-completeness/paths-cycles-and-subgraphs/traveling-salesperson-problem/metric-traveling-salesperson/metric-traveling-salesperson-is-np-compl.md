# METRIC TRAVELING SALESPERSON is NP-complete

The decision problem [METRIC TRAVELING SALESPERSON](metric-traveling-salesperson-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC TRAVELING SALESPERSON belongs to NP](metric-traveling-salesperson-mem-np.md), and [SAT reduces to METRIC TRAVELING SALESPERSON](sat-dec-poly-many-one-red-metric-traveli-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Traveling Salesperson Dec](metric-traveling-salesperson-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC TRAVELING SALESPERSON belongs to NP](metric-traveling-salesperson-mem-np.md)
- [SAT reduces to METRIC TRAVELING SALESPERSON](sat-dec-poly-many-one-red-metric-traveli-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND22] (distances `1` and `2`).
