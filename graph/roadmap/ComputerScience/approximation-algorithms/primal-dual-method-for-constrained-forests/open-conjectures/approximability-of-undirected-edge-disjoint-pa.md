# Approximability of Undirected Edge-Disjoint Paths

What is the best polynomial-time approximation ratio for the maximum edge-disjoint paths problem in undirected graphs? The best known ratio is $O(\sqrt{n})$, hardness is known only up to $n^{\Omega(1/(\log\log n)^2)}$ under a complexity assumption, and the true exponent is unknown.

An instance is a finite undirected graph $G=(V,E)$ with $n=|V|$ and a list of demand pairs $(s_1,t_1),\dots,(s_k,t_k)$ of vertices. A solution is a set $I\subseteq\{1,\dots,k\}$ and, for every $i\in I$, a path $P_i$ from $s_i$ to $t_i$ in $G$, such that the paths $P_i$ are pairwise edge-disjoint; its value is $|I|$, and $\mathrm{OPT}$ is the largest value. An $\alpha(n)$-approximation algorithm outputs, in polynomial time, a solution of value at least $\mathrm{OPT}/\alpha(n)$. The question: determine the smallest achievable $\alpha(n)$ up to lower-order factors. In particular,

- is there a polynomial-time $n^{1/2-\delta}$-approximation for some constant $\delta>0$?
- is approximation within $n^{c}$ hard for some constant $c>0$, under a standard assumption?

## What would settle it

A polynomial-time algorithm with ratio $n^{1/2-\delta}$, or with ratio $n^{o(1)}$, would improve the upper bound. A hardness reduction for ratio $n^{c}$ with a constant $c>0$ would show polynomial hardness; matching exponents on both sides would determine the approximability.

## Status

As of 2026-12-12, Chekuri, Khanna and Shepherd, and Chuzhoy, Kim and Nimavat, leave the gap between these bounds open in the versions cited; this page does not certify its present status. Chekuri, Khanna and Shepherd give an $O(\sqrt{n})$-approximation and show that the multicommodity flow relaxation has integrality gap $\Omega(\sqrt{n})$, so better algorithms must go beyond that relaxation. Andrews, Chuzhoy, Guruswami, Khanna, Talwar and Zhang prove $\Omega(\log^{1/2-\varepsilon}n)$ hardness. Chuzhoy, Kim and Nimavat prove $2^{\Omega(\sqrt{\log n})}$ hardness unless NP $\subseteq$ DTIME$(n^{O(\log n)})$, and later $2^{\Omega(\log^{1-\varepsilon}n)}$ hardness unless NP $\subseteq$ RTIME$(n^{\mathrm{poly}\log n})$ and $n^{\Omega(1/(\log\log n)^2)}$ hardness unless NP $\subseteq$ RTIME$(2^{n^{\delta}})$ for some $\delta>0$, already in wall graphs. With congestion $2$ allowed, polylogarithmic approximation is known (Chuzhoy and Li). Restricted variants appear among the [length-bounded edge-disjoint path problems](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/length-bounded-disjoint-paths/maximum-fixed-length-edge-disjoint-paths.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Chekuri, S. Khanna and F. B. Shepherd, "An $O(\sqrt{n})$ approximation and integrality gap for disjoint paths and unsplittable flow", Theory of Computing 2 (2006), [https://doi.org/10.4086/toc.2006.v002a007](https://doi.org/10.4086/toc.2006.v002a007).
- J. Chuzhoy, D. H. K. Kim and R. Nimavat, "New hardness results for routing on disjoint paths", Proceedings of the 49th ACM Symposium on Theory of Computing (STOC 2017); arXiv:1611.05429v1, [https://arxiv.org/abs/1611.05429v1](https://arxiv.org/abs/1611.05429v1), abstract.
- J. Chuzhoy, D. H. K. Kim and R. Nimavat, "Almost polynomial hardness of node-disjoint paths in grids", Proceedings of the 50th ACM Symposium on Theory of Computing (STOC 2018); arXiv:1711.01980v1, [https://arxiv.org/abs/1711.01980v1](https://arxiv.org/abs/1711.01980v1), abstract.
- M. Andrews, J. Chuzhoy, V. Guruswami, S. Khanna, K. Talwar and L. Zhang, "Inapproximability of edge-disjoint paths and low congestion routing on undirected graphs", Combinatorica (2010).
- J. Chuzhoy and S. Li, "A polylogarithmic approximation algorithm for edge-disjoint paths with congestion 2", Journal of the ACM (2016).
