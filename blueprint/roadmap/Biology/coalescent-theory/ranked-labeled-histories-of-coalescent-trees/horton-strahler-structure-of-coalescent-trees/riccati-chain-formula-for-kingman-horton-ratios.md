# Riccati-chain formula for Kingman Horton ratios

This page concerns the limiting branch counts of the tree of Kingman's $N$-coalescent. It asks how the asymptotic Horton ratio of each Horton–Strahler order can be computed explicitly, through a chain of ordinary differential equations.

**Setting.** Let $T^{(N)}_{\mathrm K}$ be the binary tree recording the merger history of Kingman's $N$-coalescent (every pair of clusters merges at rate $1/N$; leaves are the $N$ initial particles, the root is the last merger). Horton–Strahler orders are assigned from the leaves down: a leaf has order $1$, and a vertex whose two children have orders $i$ and $j$ has order $\max(i,j)$ if $i \ne j$ and order $i+1$ if $i = j$. A branch of order $j$ is a maximal connected chain of vertices and edges of order $j$. Let $N_j = N^{(N)}_j$ be the number of branches of Horton–Strahler order $j$ in $T^{(N)}_{\mathrm K}$, and let $\mathcal N_j$ be the finite limit in probability of $N_j/N$ as $N \to \infty$ (the asymptotic Horton ratio). Let $g_1(x) = \frac{2}{x+2}$ for $x \ge 0$, and for $j \ge 1$ let $g_{j+1}$ be the solution on $x \ge 0$ of

$$g'_{j+1} - \frac{g_j^2}{2} + g_j\,g_{j+1} = 0, \qquad g_{j+1}(0) = 0.$$

**Theorem.** For each $j \ge 1$, $\mathcal N_j = \frac12 \int_0^\infty g_j(x)^2\,dx$.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Horton ratios of Kingman's coalescent tree exist](horton-ratios-of-kingman-s-coalescent-tree-exist.md)

## Proof depends on

None.

## Expansion

In the hydrodynamic limit, the fraction of clusters carrying a branch of order $k$ obeys a Smoluchowski-type system: two clusters of equal order $k$ merge into order $k+1$, while unequal orders keep the larger one. A change of variables turns the system into the quasilinear Riccati chain for $g_j$ above, with $g_1$ the total cluster density $2/(x+2)$.

## Sources

- Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", *Probab. Surv.* 17 (2020), 1-213. <https://doi.org/10.1214/19-PS331>
- Preprint version (the locators in this item follow its numbering): Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", arXiv:1905.02629 (2019), the statement of the asymptotic Horton ratios of Kingman's coalescent tree through the ODE system for $g_j$, in the section containing Theorem 21, <https://doi.org/10.48550/arXiv.1905.02629>.
