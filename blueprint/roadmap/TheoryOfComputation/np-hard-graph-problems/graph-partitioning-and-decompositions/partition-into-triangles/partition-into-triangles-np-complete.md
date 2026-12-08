# PARTITION INTO TRIANGLES is NP-complete

The decision problem PARTITION INTO TRIANGLES
lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to
PARTITION INTO TRIANGLES.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO TRIANGLES belongs to NP](partition-into-triangles-mem-np.md), and [SAT reduces to PARTITION INTO TRIANGLES](sat-dec-poly-many-one-red-partition-into.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO TRIANGLES as a decision problem](partition-into-triangles-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO TRIANGLES belongs to NP](partition-into-triangles-mem-np.md)
- [SAT reduces to PARTITION INTO TRIANGLES](sat-dec-poly-many-one-red-partition-into.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PARTITION INTO TRIANGLES; David G. Kirkpatrick and Pavol Hell, "On the complexity of general graph factor problems", SIAM Journal on Computing 12 (1983), 601-609.
