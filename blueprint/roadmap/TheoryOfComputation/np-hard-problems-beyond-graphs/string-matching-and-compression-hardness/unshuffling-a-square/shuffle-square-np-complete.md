# UNSHUFFLING A SQUARE is NP-complete

The UNSHUFFLING A SQUARE decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNSHUFFLING A SQUARE belongs to NP](shuffle-square-mem-np.md), and [SAT reduces to UNSHUFFLING A SQUARE](sat-dec-poly-many-one-red-shuffle-square.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNSHUFFLING A SQUARE as a decision problem](shuffle-square-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNSHUFFLING A SQUARE belongs to NP](shuffle-square-mem-np.md)
- [SAT reduces to UNSHUFFLING A SQUARE](sat-dec-poly-many-one-red-shuffle-square.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Buss and M. Soltys, "Unshuffling a square is NP-hard", Journal of Computer and System Sciences 80(4) (2014), 766-776, doi:10.1016/j.jcss.2013.11.002, arXiv:1211.7161 (Section 1, definition of shuffle and square; Theorem 3).
