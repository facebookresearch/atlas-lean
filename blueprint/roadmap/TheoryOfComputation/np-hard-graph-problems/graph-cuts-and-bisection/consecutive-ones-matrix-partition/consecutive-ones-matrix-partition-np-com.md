# CONSECUTIVE ONES MATRIX PARTITION is NP-complete

The CONSECUTIVE ONES MATRIX PARTITION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONSECUTIVE ONES MATRIX PARTITION belongs to NP](consecutive-ones-matrix-partition-mem-np.md), and [SAT reduces to CONSECUTIVE ONES MATRIX PARTITION](sat-dec-poly-many-one-red-consecutive-on.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONSECUTIVE ONES MATRIX PARTITION as a decision problem](consecutive-ones-matrix-partition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONSECUTIVE ONES MATRIX PARTITION belongs to NP](consecutive-ones-matrix-partition-mem-np.md)
- [SAT reduces to CONSECUTIVE ONES MATRIX PARTITION](sat-dec-poly-many-one-red-consecutive-on.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR15] CONSECUTIVE ONES MATRIX PARTITION (attributed to W. Lipski, Jr. [1978], private communication).
