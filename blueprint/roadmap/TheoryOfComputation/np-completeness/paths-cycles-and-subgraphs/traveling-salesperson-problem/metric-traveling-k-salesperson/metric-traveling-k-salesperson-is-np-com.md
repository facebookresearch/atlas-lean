# METRIC TRAVELING K-SALESPERSON is NP-complete

The decision problem [METRIC TRAVELING K-SALESPERSON](metric-traveling-ksalesperson-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC TRAVELING K-SALESPERSON belongs to NP](metric-traveling-ksalesperson-mem-np.md), and [SAT reduces to METRIC TRAVELING K-SALESPERSON](sat-dec-poly-many-one-red-metric-traveli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Traveling KSalesperson Dec](metric-traveling-ksalesperson-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC TRAVELING K-SALESPERSON belongs to NP](metric-traveling-ksalesperson-mem-np.md)
- [SAT reduces to METRIC TRAVELING K-SALESPERSON](sat-dec-poly-many-one-red-metric-traveli.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM METRIC TRAVELING K-SALESPERSON PROBLEM; Frederickson, Hecht, and Kim (1978); Garey and Johnson (1979), [ND22].
