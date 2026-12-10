# Horton ratios of Kingman's coalescent tree exist

This page concerns the tree that records the merger history of Kingman's $N$-coalescent. It asks whether the number of branches of each Horton–Strahler order, divided by the number $N$ of particles, settles to a deterministic limit as $N$ grows.

**Setting.** Let $T^{(N)}_{\mathrm K}$ be the binary tree recording the merger history of Kingman's $N$-coalescent (every pair of clusters merges at rate $1/N$; leaves are the $N$ initial particles, the root is the last merger). Horton–Strahler orders are assigned from the leaves down: a leaf has order $1$, and a vertex whose two children have orders $i$ and $j$ has order $\max(i,j)$ if $i \ne j$ and order $i+1$ if $i = j$. A branch of order $j$ is a maximal connected chain of vertices and edges of order $j$. Let $N_j = N^{(N)}_j$ be the number of branches of Horton–Strahler order $j$ in $T^{(N)}_{\mathrm K}$. When the limit of $N_j/N$ exists, it is written $\mathcal N_j$ and called the asymptotic Horton ratio of order $j$.

**Theorem.** For each $j \ge 1$, $N_j/N \to \mathcal N_j$ in probability as $N \to \infty$, with $\mathcal N_j$ finite.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

None.

## Expansion

In the hydrodynamic limit, the fraction of clusters carrying a branch of order $k$ obeys a Smoluchowski-type system: two clusters of equal order $k$ merge into order $k+1$, while unequal orders keep the larger one. T. Kurtz's limit theorem for density-dependent population processes gives the law of large numbers.

## Sources

- Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", *Probab. Surv.* 17 (2020), 1-213. <https://doi.org/10.1214/19-PS331>
- Preprint version (the locators in this item follow its numbering): Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", arXiv:1905.02629 (2019), section "Kingman's coalescent process", Theorem 23(i), <https://doi.org/10.48550/arXiv.1905.02629>.
