# (n²−1)-PUZZLE SHORTEST SOLUTION is NP-complete

The decision problem [(n²−1)-PUZZLE SHORTEST SOLUTION](n-puzzle-shortest-solution-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP](n-puzzle-shortest-solution-mem-np.md), and [SAT reduces to (n²−1)-PUZZLE SHORTEST SOLUTION](sat-dec-poly-many-one-red-n-puzzle-short.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [N Puzzle Shortest Solution Dec](n-puzzle-shortest-solution-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [(n²−1)-PUZZLE SHORTEST SOLUTION belongs to NP](n-puzzle-shortest-solution-mem-np.md)
- [SAT reduces to (n²−1)-PUZZLE SHORTEST SOLUTION](sat-dec-poly-many-one-red-n-puzzle-short.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ratner and Warmuth (1990); Demaine and Rudoy (2018).
