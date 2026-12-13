# Polynomial dependence on k in the exponent for k-disjoint shortest paths

Can $k$-Disjoint Shortest Paths in undirected $n$-vertex graphs be solved in time $n^{p(k)}$ for a polynomial $p$? Fixed-parameter tractability in $k$ is ruled out unless $\mathrm{FPT} = \mathrm{W}[1]$, and the best known algorithm runs in time $n^{O(k \cdot k!)}$.

An instance consists of an undirected graph $G$ with $n$ vertices and unit edge lengths and $k$ terminal pairs $(s_1, t_1), \dots, (s_k, t_k)$. It is a yes-instance if there are pairwise vertex-disjoint paths $P_1, \dots, P_k$ such that each $P_i$ is a shortest $s_i$-$t_i$ path in $G$. The question asks whether there are a polynomial $p$ and an algorithm deciding every instance in time

$$
O\big(n^{p(k)}\big),
$$

with the implicit constant allowed to depend on $k$.

## What would settle it

An algorithm with running time $n^{\mathrm{poly}(k)}$ would answer the question positively. A conditional lower bound, for instance from the Satisfiability Hypothesis (Weak ETH; MIT Hardness Group, arXiv:2611.02650v2, unrefereed) following the late-2026 refutations of ETH (Mazor and Pass, ECCC TR26-347, unrefereed), ruling out time $n^{p(k)}$ for every polynomial $p$ would answer it negatively.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Lochet gave the first polynomial-time algorithm for every fixed $k$, with running time $n^{O(k^{5^k})}$. Bentert, Nichterlein, Renken and Zschoche improve this to $O(k \cdot n^{16k \cdot k! + k + 1})$ and solve the case $k = 2$ in time $O(nm)$. They also prove that the problem is W[1]-hard with respect to $k$, which settles its fixed-parameter status negatively under the standard assumption: it is not [fixed-parameter tractable](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md) unless $\mathrm{FPT} = \mathrm{W}[1]$, so the degree of the polynomial must grow with $k$. The open follow-up question, which they pose as a challenge for future work, is how fast that degree must grow; in particular, whether the factor $k!$ in the exponent can be reduced to a polynomial in $k$.

## Depends on

- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

None.

## Sources

- M. Bentert, A. Nichterlein, M. Renken, P. Zschoche, "Using a Geometric Lens to Find k Disjoint Shortest Paths", ICALP 2021, DOI 10.4230/LIPIcs.ICALP.2021.26, arXiv:2007.12502v2.
- W. Lochet, "A Polynomial Time Algorithm for the k-Disjoint Shortest Paths Problem", SODA 2021.
- N. Mazor and R. Pass, "Counting from Geographic Information Retrieval: An Elementary Refutation of ETH", *ECCC* TR26-347 (November 2026, unrefereed), [ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/).
- MIT Hardness Group, J. Brunner, E. D. Demaine, F. Frei, T. Gomez, M. Hecher, J. Li, J. Lynch, "ETH is Dead, Long Live SH", unrefereed preprint, [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2).
