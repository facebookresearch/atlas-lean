# SHORTEST SOLUTION OF THE (n²−1)-PUZZLE is NP-complete

The decision problem SHORTEST SOLUTION OF THE (n²−1)-PUZZLE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP](n-puzzle-shortest-solution-mem-np.md), and [SAT reduces to (n²−1)-PUZZLE SHORTEST SOLUTION](sat-dec-poly-many-one-red-n-puzzle-short.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [N Puzzle Shortest Solution Dec](n-puzzle-shortest-solution-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP](n-puzzle-shortest-solution-mem-np.md)
- [SAT reduces to (n²−1)-PUZZLE SHORTEST SOLUTION](sat-dec-poly-many-one-red-n-puzzle-short.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Ratner and M. Warmuth, "The (n²−1)-puzzle and related relocation problems", Journal of Symbolic Computation 10(2) (1990), 111-137, doi:10.1016/S0747-7171(08)80001-6.
- E. D. Demaine and M. Rudoy, "A simple proof that the (n²−1)-puzzle is hard", Theoretical Computer Science 732 (2018), 80-84, doi:10.1016/j.tcs.2018.04.031 (Problem 1).
