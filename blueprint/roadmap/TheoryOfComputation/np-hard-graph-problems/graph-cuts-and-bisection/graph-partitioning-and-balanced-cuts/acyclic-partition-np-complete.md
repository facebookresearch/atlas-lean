# ACYCLIC PARTITION is NP-complete

The decision problem ACYCLIC PARTITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACYCLIC PARTITION belongs to NP](acyclic-partition-mem-np.md), and [SAT reduces to ACYCLIC PARTITION](sat-dec-poly-many-one-red-acyclic-partit-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ACYCLIC PARTITION as a decision problem](acyclic-partition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ACYCLIC PARTITION belongs to NP](acyclic-partition-mem-np.md)
- [SAT reduces to ACYCLIC PARTITION](sat-dec-poly-many-one-red-acyclic-partit-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND15] ACYCLIC PARTITION (credited there to Garey and Johnson, unpublished; transformation from X3C).
