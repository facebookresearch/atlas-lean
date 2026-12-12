# Integrality Gap of the Bidirected Cut LP for Steiner Tree

What is the integrality gap of the bidirected cut relaxation for the Steiner tree problem in graphs? It is known to lie between $8/7$ and $1.9988$, and its exact value is unknown.

An instance is a finite connected undirected graph $G=(V,E)$ with costs $c:E\to\mathbb{Q}_{\ge0}$ and a terminal set $R\subseteq V$ with $|R|\ge2$. Let $\mathrm{OPT}$ be the minimum cost of a tree in $G$ containing $R$. Fix a root $r\in R$ and replace each edge $\{u,v\}$ by two arcs $(u,v)$ and $(v,u)$ of cost $c(\{u,v\})$; write $\delta^+(U)$ for the arcs leaving $U\subseteq V$. The bidirected cut relaxation is

$$
\mathrm{BCR}=\min\Big\{\sum_{a}c_a z_a:\ z\ge0,\ z(\delta^+(U))\ge1\ \text{for all }U\subseteq V\setminus\{r\}\text{ with }U\cap R\neq\emptyset\Big\}.
$$

Its value does not depend on the choice of root. The integrality gap is

$$
\gamma_{\mathrm{BCR}}=\sup\Big\{\frac{\mathrm{OPT}}{\mathrm{BCR}}:\ \text{instances with }\mathrm{BCR}>0\Big\}.
$$

The question: determine $\gamma_{\mathrm{BCR}}$. In particular, is $\gamma_{\mathrm{BCR}}$ at most the upper bound $\ln 4$ proved for the integrality gap of the hypergraphic relaxation, or at most $4/3$?

## What would settle it

An instance family with ratio tending to some value $\gamma_0$, together with a proof that $\mathrm{OPT}\le\gamma_0\,\mathrm{BCR}$ on every instance, would determine $\gamma_{\mathrm{BCR}}$. Either a lower-bound construction above $8/7$ or an upper bound substantially below $1.9988$ would be progress.

## Status

As of 2026-12-12, Byrka, Grandoni, Rothvoß and Sanità state that the gap of BCR is believed to be smaller than its known upper bound and record $8/7$ as the best lower bound, and Byrka, Grandoni and Traub leave the exact gap open, in the versions cited; this page does not certify its present status. Edmonds proved that BCR is integral when every vertex is a terminal. Byrka, Grandoni and Traub prove $\gamma_{\mathrm{BCR}}\le1.9988$, the first bound below the gap $2$ of the undirected cut relaxation. The [primal-dual Goemans–Williamson bound](../exists-forest-cost-le-of-lp-feasible.md) gives the factor $2$ for the undirected relaxation, and the [terminal spanning tree](../../metric-k-center-steiner-tree-and-tsp/metric-steiner-tree-mst-two-approximation.md) is a $2$-approximation.

## Depends on

- [Is Minimum Steiner Tree](../../metric-k-center-steiner-tree-and-tsp/is-minimum-steiner-tree.md)

## Proof depends on

None.

## Sources

- J. Byrka, F. Grandoni and V. Traub, "The bidirected cut relaxation for Steiner tree has integrality gap smaller than 2", Proceedings of the 65th IEEE Symposium on Foundations of Computer Science (FOCS 2024); arXiv:2407.19905v2, [https://arxiv.org/abs/2407.19905v2](https://arxiv.org/abs/2407.19905v2), abstract.
- J. Byrka, F. Grandoni, T. Rothvoß and L. Sanità, "Steiner tree approximation via iterative randomized rounding", Journal of the ACM 60(1) (2013), [https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf](https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf).
- M. X. Goemans, N. Olver, T. Rothvoß and R. Zenklusen, "Matroids and integrality gaps for hypergraphic Steiner tree relaxations", Proceedings of the 44th ACM Symposium on Theory of Computing (STOC 2012).
