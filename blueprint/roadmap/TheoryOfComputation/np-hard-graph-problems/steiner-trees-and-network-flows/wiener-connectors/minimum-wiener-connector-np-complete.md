# MINIMUM WIENER CONNECTOR is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a connected simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, a list $Q$ of distinct query vertices and a positive integer $K$, decide whether some vertex set $S \supseteq Q$ induces a connected subgraph in which the sum of the distances over all unordered pairs of vertices of $S$ is at most $K$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM WIENER CONNECTOR belongs to NP](minimum-wiener-connector-mem-np.md), and [SAT reduces to MINIMUM WIENER CONNECTOR](sat-dec-poly-many-one-red-minimum-wiener.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MINIMUM WIENER CONNECTOR as a decision problem](minimum-wiener-connector-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM WIENER CONNECTOR belongs to NP](minimum-wiener-connector-mem-np.md)
- [SAT reduces to MINIMUM WIENER CONNECTOR](sat-dec-poly-many-one-red-minimum-wiener.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- N. Ruchansky, F. Bonchi, D. García-Soriano, F. Gullo and N. Kourtellis, "The minimum Wiener connector problem", in *Proceedings of the 2015 ACM SIGMOD International Conference on Management of Data* (2015), 1587-1602, doi:10.1145/2723372.2749449 (Problem 1 and Theorem 2; arXiv:1504.00513).
