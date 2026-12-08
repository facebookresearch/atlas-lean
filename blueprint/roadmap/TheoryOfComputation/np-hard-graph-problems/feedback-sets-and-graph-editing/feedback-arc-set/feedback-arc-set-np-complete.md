# FEEDBACK ARC SET is NP-complete

The decision problem FEEDBACK ARC SET belongs to NP, and
every decision problem in NP reduces to FEEDBACK ARC SET by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK ARC SET belongs to NP](feedback-arc-set-mem-np.md), and [SAT reduces to FEEDBACK ARC SET](sat-dec-poly-many-one-red-feedback-arc-s-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK ARC SET as a decision problem](feedback-arc-set-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK ARC SET belongs to NP](feedback-arc-set-mem-np.md)
- [SAT reduces to FEEDBACK ARC SET](sat-dec-poly-many-one-red-feedback-arc-s-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), FEEDBACK ARC SET; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
