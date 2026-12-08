# Few added leaves make hybridisation tree-child

This page asks whether attaching a small number of auxiliary leaves to every tree of a finite set of rooted phylogenetic trees can turn the problem of minimising hybridisation over all phylogenetic networks into the same problem over tree-child networks.

**Setting.** Let $\mathcal{P}$ be a finite set of rooted phylogenetic $X$-trees (not necessarily binary), $|X| \ge 2$. A rooted phylogenetic network $N$ on $X$ *displays* a phylogenetic $X$-tree $\mathcal T$ if, up to suppressing vertices with in-degree one and out-degree one, some binary refinement of $\mathcal T$ (a binary tree from which $\mathcal T$ is obtained by contracting internal edges) can be obtained from $N$ by deleting edges, leaves not in $X$ and any resulting vertices of out-degree zero; $N$ displays $\mathcal{P}$ if it displays every tree of $\mathcal P$; its hybridisation number is $h(N) = \sum_{v}(d^-(v) - 1)$ over vertices with in-degree $d^-(v) \ge 1$ other than the root. A *reticulation* is a vertex with in-degree at least two. Let $h(\mathcal{P})$ be the minimum of $h(N)$ over all networks displaying $\mathcal{P}$, and $h_{\mathrm{tc}}(\mathcal{P})$ the minimum over tree-child networks (every non-leaf vertex has a child that is not a reticulation).

*Attaching* a new leaf $z$ to a tree means subdividing an edge and hanging $z$ there, adding $z$ above the root, or joining $z$ to an existing interior vertex. Attaching a set $Z$ of auxiliary leaves ($Z \cap X = \emptyset$) to $\mathcal{P}$ attaches the leaves of $Z$ to each tree, which gives trees on $X \cup Z$; for such trees $h$ and $h_{\mathrm{tc}}$ are defined in the same way, with $X \cup Z$ in place of $X$.

**Theorem.** For every finite set $\mathcal{P}$ of phylogenetic $X$-trees, there is a set $Z$ of auxiliary leaves with $|Z| \le h_{\mathrm{tc}}(\mathcal{P})$ and a collection $\mathcal{P}_Z$ obtained from $\mathcal{P}$ by attaching $Z$ such that $h(\mathcal{P}) = h_{\mathrm{tc}}(\mathcal{P}_Z)$: adding few leaves turns the general hybridisation problem into the tree-child one.

## Expansion

For arbitrary networks the obstacle is that a reticulation may have no leaf "beneath" it to pick; attaching an auxiliary leaf below each problematic reticulation makes the network tree-child without changing its hybridisation number, and at most $h_{\mathrm{tc}}(\mathcal{P})$ such leaves are needed.

## Sources

- Simone Linz and Charles Semple, "Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies", arXiv:1712.04131 (2017), Theorem 4.2, <https://doi.org/10.48550/arXiv.1712.04131>. Published version: Advances in Applied Mathematics, 105:102-129, 2019, <https://doi.org/10.1016/j.aam.2019.01.004>.
