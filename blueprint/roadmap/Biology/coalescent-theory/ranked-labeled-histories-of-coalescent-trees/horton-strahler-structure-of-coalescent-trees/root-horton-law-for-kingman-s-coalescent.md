# Root-Horton law for Kingman's coalescent

This page concerns the asymptotic Horton ratios of the tree of Kingman's $N$-coalescent. It asks how fast these ratios decay with the Horton–Strahler order, and which geometric rate (Horton exponent) describes that decay.

**Setting.** Let $T^{(N)}_{\mathrm K}$ be the binary tree recording the merger history of Kingman's $N$-coalescent (every pair of clusters merges at rate $1/N$; leaves are the $N$ initial particles, the root is the last merger). Horton–Strahler orders are assigned from the leaves down: a leaf has order $1$, and a vertex whose two children have orders $i$ and $j$ has order $\max(i,j)$ if $i \ne j$ and order $i+1$ if $i = j$. A branch of order $j$ is a maximal connected chain of vertices and edges of order $j$. Let $N_j = N^{(N)}_j$ be the number of branches of Horton–Strahler order $j$ in $T^{(N)}_{\mathrm K}$, and let the asymptotic Horton ratio $\mathcal N_j$ be the finite limit in probability of $N_j/N$ as $N \to \infty$. The ratios obey the root-Horton law with Horton exponent $R$ when $\mathcal N_j^{-1/j}$ converges to $R$ as $j \to \infty$.

**Theorem.** The asymptotic Horton ratios satisfy the root-Horton law

$$\lim_{j\to\infty} \mathcal N_j^{-1/j} = R, \qquad 2 \le R \le 4.$$

Numerically $R = 3.0438279\ldots$, below the value $R = 4$ of the critical binary Galton–Watson tree.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Horton ratios of Kingman's coalescent tree exist](horton-ratios-of-kingman-s-coalescent-tree-exist.md)

## Proof depends on

- [Riccati-chain formula for Kingman Horton ratios](riccati-chain-formula-for-kingman-horton-ratios.md)

## Expansion

The bounds $2 \le \mathcal N_j/\mathcal N_{j+1} \le 4$ follow from integral identities of the Riccati chain for $g_j$, such as $\frac12\int g_k^2 = \int g_k g_{k+1}$ (Proposition 16). The theorem identifies the coalescent genealogy of a large neutral sample as a self-similar branching structure in the Horton sense, with a Horton exponent different from that of critical branching trees.

## Sources

- Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", *Probab. Surv.* 17 (2020), 1-213. <https://doi.org/10.1214/19-PS331>
- Preprint version (the locators in this item follow its numbering): Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", arXiv:1905.02629 (2019), section "Kingman's coalescent process", Theorem 23(ii), <https://doi.org/10.48550/arXiv.1905.02629>.
