# 3-DIMENSIONAL MATCHING is NP-complete

The decision problem 3-DIMENSIONAL MATCHING on
bitstrings is in NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-DIMENSIONAL MATCHING belongs to NP](three-dimensional-matching-mem-np.md), and [SAT reduces to 3-DIMENSIONAL MATCHING](sat-dec-poly-many-one-red-three-dimensio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [3-DIMENSIONAL MATCHING as a decision problem](three-dimensional-matching-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-DIMENSIONAL MATCHING belongs to NP](three-dimensional-matching-mem-np.md)
- [SAT reduces to 3-DIMENSIONAL MATCHING](sat-dec-poly-many-one-red-three-dimensio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), 3-DIMENSIONAL MATCHING; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
