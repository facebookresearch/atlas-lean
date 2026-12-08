# ACYCLIC PARTITION WITH UNIT WEIGHTS AND COSTS is NP-complete

The decision problem ACYCLIC PARTITION WITH UNIT WEIGHTS AND COSTS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACYCLIC PARTITION with unit weights and costs belongs to NP](acyclic-partition-unit-weights-mem-np.md), and [SAT reduces to ACYCLIC PARTITION with unit weights and costs](sat-dec-poly-many-one-red-acyclic-partit-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ACYCLIC PARTITION WITH UNIT WEIGHTS AND COSTS as a decision problem](acyclic-partition-unit-weights-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ACYCLIC PARTITION with unit weights and costs belongs to NP](acyclic-partition-unit-weights-mem-np.md)
- [SAT reduces to ACYCLIC PARTITION with unit weights and costs](sat-dec-poly-many-one-red-acyclic-partit-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND15] ACYCLIC PARTITION, p. 209, comment: "Remains NP-complete even if all v ∈ V have w(v) = 1 and all a ∈ A have c(a) = 1" (the entry's reference is [Garey and Johnson, ——], unpublished; transformation from X3C).
