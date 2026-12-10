# Root-Horton law for the white-noise tree

This page concerns the level-set tree of a white-noise sequence, the tree that records how the superlevel sets of an independent random sequence merge. It asks how its branch counts behave across Horton–Strahler orders as the sequence grows long.

**Setting.** Horton–Strahler orders are assigned from the leaves down: a leaf has order $1$, and a vertex whose two children have orders $i$ and $j$ has order $\max(i,j)$ if $i \ne j$ and order $i+1$ if $i = j$. A branch of order $j$ is a maximal connected chain of vertices and edges of order $j$. The level-set tree of a finite sequence of distinct values records how the connected components of its superlevel sets appear and merge as the level decreases: its leaves are the local maxima, and its internal vertices are the local minima at which two components merge. A discrete white noise of length $n$ is a sequence of $n$ independent random variables with a common atomless distribution. Let $W^{(N)}_1,\dots,W^{(N)}_{N-1}$ be a white noise of length $N-1$, and let the extended white noise $\tilde W^{(N)}$ be the sequence of $2N-1$ values with $N$ local maxima built from it, in which the white-noise values are the local minima separating consecutive maxima. Let $T^{(N)}_{\mathrm K}$ be the binary tree recording the merger history of Kingman's $N$-coalescent (every pair of clusters merges at rate $1/N$), and let $\mathcal N_j$ be the limit in probability of $N^{-1}$ times its number of branches of order $j$. A tree family obeys the root-Horton law with Horton exponent $R$ when its asymptotic Horton ratios $\mathcal N_j$ satisfy $\lim_{j\to\infty}\mathcal N_j^{-1/j} = R$.

**Theorem.** As $N \to \infty$, the white-noise tree obeys the same root-Horton law as $T^{(N)}_{\mathrm K}$: the level-set tree of $\tilde W^{(N)}$, equivalently (after one Horton pruning) of a discrete white noise of length $N-1$, has asymptotic Horton ratios with $\lim_{j\to\infty}\mathcal N_j^{-1/j} = R$, with the same Horton exponent $R$, $2 \le R \le 4$.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Root-Horton law for Kingman's coalescent](root-horton-law-for-kingman-s-coalescent.md)
- [Kingman tree shape equals white-noise tree shape](kingman-tree-shape-equals-white-noise-tree-shape.md)

## Proof depends on

- [Root-Horton law for Kingman's coalescent](root-horton-law-for-kingman-s-coalescent.md)
- [Kingman tree shape equals white-noise tree shape](kingman-tree-shape-equals-white-noise-tree-shape.md)

## Sources

- Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", *Probab. Surv.* 17 (2020), 1-213. <https://doi.org/10.1214/19-PS331>
- Preprint version (the locators in this item follow its numbering): Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", arXiv:1905.02629 (2019), Corollary 17, <https://doi.org/10.48550/arXiv.1905.02629>.
