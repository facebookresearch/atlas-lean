# RECTILINEAR TRAVELING SALESMAN is NP-complete

The decision problem [RECTILINEAR TRAVELING SALESMAN](rectilinear-traveling-salesman-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECTILINEAR TRAVELING SALESMAN belongs to NP](rectilinear-traveling-salesman-mem-np.md), and [SAT reduces to RECTILINEAR TRAVELING SALESMAN](sat-dec-poly-many-one-red-rectilinear-tr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rectilinear Traveling Salesman Dec](rectilinear-traveling-salesman-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECTILINEAR TRAVELING SALESMAN belongs to NP](rectilinear-traveling-salesman-mem-np.md)
- [SAT reduces to RECTILINEAR TRAVELING SALESMAN](sat-dec-poly-many-one-red-rectilinear-tr.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND23], comment; Garey, Graham, and Johnson (1976).
