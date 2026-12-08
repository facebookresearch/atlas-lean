# s-CLUB is NP-complete for every fixed s ≥ 2

For every natural number $s \ge 2$, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, and a positive integer $K$, decide whether some set of at least $K$ vertices induces a subgraph of diameter at most $s$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [s-CLUB belongs to NP for every fixed `s ≥ 2`](s-club-mem-np.md), and [SAT reduces to s-CLUB for every fixed `s ≥ 2`](sat-dec-poly-many-one-red-s-club.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [s-CLUB as a decision problem](sclub-s-club-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [s-CLUB belongs to NP for every fixed `s ≥ 2`](s-club-mem-np.md)
- [SAT reduces to s-CLUB for every fixed `s ≥ 2`](sat-dec-poly-many-one-red-s-club.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Balasundaram, S. Butenko and S. Trukhanov, "Novel approaches for analyzing biological networks", Journal of Combinatorial Optimization 10(1) (2005), 23-39, doi:10.1007/s10878-005-1857-x.
- S. Hartung, C. Komusiewicz and A. Nichterlein, "On structural parameterizations for the 2-club problem", SOFSEM 2013, Lecture Notes in Computer Science 7741 (2013), 233-243, doi:10.1007/978-3-642-35843-2_21 (Section 1: the problem statement, and "For all s ≥ 1, s-Club is NP-complete on graphs of diameter s+1", citing Balasundaram, Butenko and Trukhanov).
