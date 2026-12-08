# ODD CYCLE TRANSVERSAL is NP-complete

The decision problem ODD CYCLE TRANSVERSAL, which
accepts a bitstring exactly when it decodes to a well-formed instance $(n, es, K)$ whose graph
becomes bipartite after removing some set of at most $K$ vertices, belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ODD CYCLE TRANSVERSAL belongs to NP](odd-cycle-transversal-mem-np.md), and [SAT reduces to ODD CYCLE TRANSVERSAL](sat-dec-poly-many-one-red-odd-cycle-tran.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ODD CYCLE TRANSVERSAL as a decision problem](odd-cycle-transversal-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ODD CYCLE TRANSVERSAL belongs to NP](odd-cycle-transversal-mem-np.md)
- [SAT reduces to ODD CYCLE TRANSVERSAL](sat-dec-poly-many-one-red-odd-cycle-tran.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), ODD CYCLE TRANSVERSAL (vertex deletion to a bipartite graph).
