# BALL SORT PUZZLE is NP-complete

The decision problem BALL SORT PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BALL SORT PUZZLE belongs to NP](ball-sort-puzzle-mem-np.md), and [SAT reduces to BALL SORT PUZZLE](sat-dec-poly-many-one-red-ball-sort-puzz.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ball Sort Puzzle Dec](ball-sort-puzzle-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BALL SORT PUZZLE belongs to NP](ball-sort-puzzle-mem-np.md)
- [SAT reduces to BALL SORT PUZZLE](sat-dec-poly-many-one-red-ball-sort-puzz.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Ito, J. Kawahara, S. Minato, Y. Otachi, T. Saitoh, A. Suzuki, R. Uehara, T. Uno, K. Yamanaka and R. Yoshinaka, "Sorting balls and water: equivalence and computational complexity", Theoretical Computer Science 978 (2023), 114158, doi:10.1016/j.tcs.2023.114158, Theorem 9 (BSP); arXiv:2202.09495.
