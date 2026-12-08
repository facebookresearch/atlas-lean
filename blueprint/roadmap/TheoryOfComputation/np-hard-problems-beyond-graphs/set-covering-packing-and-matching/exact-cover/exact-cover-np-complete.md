# EXACT COVER is NP-complete

The decision problem EXACT COVER is in NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXACT COVER belongs to NP](exact-cover-mem-np.md), and [SAT reduces to EXACT COVER](sat-dec-poly-many-one-red-exact-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EXACT COVER as a decision problem](exact-cover-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXACT COVER belongs to NP](exact-cover-mem-np.md)
- [SAT reduces to EXACT COVER](sat-dec-poly-many-one-red-exact-cover.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), EXACT COVER; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
