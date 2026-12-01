# GEOMETRIC TRAVELING SALESMAN is NP-complete in the `L∞` metric

The decision problem [GEOMETRIC TRAVELING SALESMAN](geometric-traveling-salesman-linfinity-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric](geometric-traveling-salesman-linfinity-m.md), and [SAT reduces to GEOMETRIC TRAVELING SALESMAN in the `L∞` metric](sat-dec-poly-many-one-red-geometric-trav.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Geometric Traveling Salesman LInfinity Dec](geometric-traveling-salesman-linfinity-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric](geometric-traveling-salesman-linfinity-m.md)
- [SAT reduces to GEOMETRIC TRAVELING SALESMAN in the `L∞` metric](sat-dec-poly-many-one-red-geometric-trav.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND23], comment; Garey, Graham, and Johnson (1976).
