# Deterministic polylogarithmic worst-case dynamic connectivity

Does there exist a deterministic fully dynamic connectivity data structure on $n$ vertices whose every edge insertion, edge deletion and connectivity query takes $O(\log^{k} n)$ worst-case time for a constant $k$? Polylogarithmic amortized deterministic bounds and polylogarithmic worst-case randomized bounds are known.

**Problem.** The fully dynamic connectivity problem of [Fully dynamic connectivity, spanning forest and minimum spanning forest problems](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/fully-dynamic-connectivity-problems.md): starting from the edgeless graph on a vertex set $V$ with $|V| = n$, an online sequence of operations $\mathrm{Insert}(u,v)$, $\mathrm{Delete}(u,v)$ for an existing edge, and $\mathrm{Connected}(u,v)$ is processed, and each query must be answered correctly for the current graph before the next operation is revealed. The sequence may be chosen adaptively by an adversary that sees all answers.

**Model.** A word RAM with word length $\Theta(\log n)$; preprocessing of the empty graph may take $\mathrm{poly}(n)$ time.

**Question.** Is there a deterministic data structure and constants $C, k$ such that for every $n \ge 2$ and every operation sequence, each single operation takes at most $C\log^{k} n$ steps?

## Depends on

- [Fully dynamic connectivity, spanning forest and minimum spanning forest problems](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/fully-dynamic-connectivity-problems.md)

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic structure with proved $\log^{O(1)} n$ worst-case time per operation, for instance a deterministic replacement for the random sketches of Kapron, King and Mountjoy or a polylogarithmic version of deterministic expander-based approaches.
- A negative answer: a lower bound of $\log^{\omega(1)} n$ for the worst-case operation time of deterministic structures; the known cell-probe lower bounds are only logarithmic.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Holm, de Lichtenberg and Thorup give a deterministic structure with $O(\log^2 n)$ amortized update time. In the worst case, sparsification gives a deterministic $O(\sqrt{n})$ bound ([Deterministic O(sqrt n) worst-case dynamic minimum spanning forest via sparsification](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/sqrt-n-worst-case-msf.md)), and Chuzhoy, Gao, Li, Nanongkai, Peng and Saranurak a deterministic $n^{o(1)}$ bound ([Deterministic fully dynamic connectivity and MSF with n^{o(1)} worst-case update time](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/deterministic-worst-case-connectivity.md)). Kapron, King and Mountjoy achieve polylogarithmic worst-case time with a randomized Monte Carlo structure against oblivious adversaries ([Kapron-King-Mountjoy: polylogarithmic worst-case dynamic connectivity against oblivious adversaries](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/kkm-worst-case-connectivity.md)). Every structure needs $\Omega(\log n)$ amortized time per operation in the cell-probe model ([Patrascu-Demaine logarithmic cell-probe lower bound for dynamic connectivity](../disjoint-sets-and-dynamic-trees/fully-dynamic-connectivity-and-spanning-forests/patrascu-demaine-connectivity-lower-bound.md)).

## Sources

- J. Holm, K. de Lichtenberg and M. Thorup, "Poly-logarithmic deterministic fully-dynamic algorithms for connectivity, minimum spanning tree, 2-edge, and biconnectivity", Journal of the ACM 48(4) (2001) 723–760.
- B. M. Kapron, V. King and B. Mountjoy, "Dynamic graph connectivity in polylogarithmic worst case time", Proceedings of the 24th ACM-SIAM Symposium on Discrete Algorithms (2013) 1131–1142.
- J. Chuzhoy, Y. Gao, J. Li, D. Nanongkai, R. Peng and T. Saranurak, "A deterministic algorithm for balanced cut with applications to dynamic connectivity, flows, and beyond", Proceedings of the 61st IEEE Symposium on Foundations of Computer Science (2020); [arXiv:1910.08025v2](https://arxiv.org/abs/1910.08025v2).
- M. Pătraşcu and E. D. Demaine, "Logarithmic lower bounds in the cell-probe model", SIAM Journal on Computing 35(4) (2006) 932–963, [doi:10.1137/S0097539705447256](https://doi.org/10.1137/S0097539705447256).
