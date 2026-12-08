# PARTITION INTO PATHS OF LENGTH 2 is NP-complete

The decision problem PARTITION INTO PATHS
OF LENGTH 2 belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARTITION INTO PATHS OF LENGTH 2 belongs to NP](partition-into-p3s-mem-np.md), and [SAT reduces to PARTITION INTO PATHS OF LENGTH 2](sat-dec-poly-many-one-red-partition-into.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARTITION INTO PATHS OF LENGTH 2](partition-into-p3s-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARTITION INTO PATHS OF LENGTH 2 belongs to NP](partition-into-p3s-mem-np.md)
- [SAT reduces to PARTITION INTO PATHS OF LENGTH 2](sat-dec-poly-many-one-red-partition-into.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), PARTITION INTO PATHS; Martin E. Dyer and Alan M. Frieze, "On the complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10 (1985), 139-153.
