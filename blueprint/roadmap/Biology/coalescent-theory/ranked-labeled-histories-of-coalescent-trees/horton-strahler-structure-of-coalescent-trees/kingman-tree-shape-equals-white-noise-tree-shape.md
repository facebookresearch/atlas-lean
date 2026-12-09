# Kingman tree shape equals white-noise tree shape

This page compares two random binary trees for a fixed number $N$ of particles: the tree recording the mergers of Kingman's $N$-coalescent, and the level-set tree of a white-noise sequence. It asks whether their combinatorial shapes have the same distribution.

**Setting.** Let $T^{(N)}_{\mathrm K}$ be the binary tree recording the merger history of Kingman's $N$-coalescent (every pair of clusters merges at rate $1/N$; leaves are the $N$ initial particles, the root is the last merger). The combinatorial shape $\mathrm{shape}(T)$ of a tree $T$ is the tree obtained by forgetting its edge lengths and its planar embedding. The level-set tree of a finite sequence of distinct values records how the connected components of its superlevel sets appear and merge as the level decreases: its leaves are the local maxima, and its internal vertices are the local minima at which two components merge. A discrete white noise of length $n$ is a sequence of $n$ independent random variables with a common atomless distribution, so that all orderings of its values are equally likely. Let $W^{(N)}_1,\dots,W^{(N)}_{N-1}$ be a white noise of length $N-1$. The extended white noise $\tilde W^{(N)}$ is the sequence of $2N-1$ values obtained by placing a value larger than every $W^{(N)}_i$ before $W^{(N)}_1$, between each pair of consecutive values $W^{(N)}_i, W^{(N)}_{i+1}$, and after $W^{(N)}_{N-1}$; it has these $N$ inserted values as its local maxima, and the white-noise values are the local minima separating consecutive maxima. Horton pruning removes every leaf with its parental edge and then merges each remaining chain of degree-two vertices into a single edge.

**Theorem.** For every $N$, the combinatorial shape of $T^{(N)}_{\mathrm K}$ has the same law as the shape of the level-set tree of the extended white noise $\tilde W^{(N)}$; equivalently, one Horton pruning of $\mathrm{shape}(T^{(N)}_{\mathrm K})$ has the law of the level-set tree of a discrete white noise of length $N-1$.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

None.

## Sources

- Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", *Probab. Surv.* 17 (2020), 1-213. <https://doi.org/10.1214/19-PS331>
- Preprint version (the locators in this item follow its numbering): Yevgeniy Kovchegov and Ilya Zaliapin, "Random self-similar trees: A mathematical theory of Horton laws", arXiv:1905.02629 (2019), Theorem 21 and (183), <https://doi.org/10.48550/arXiv.1905.02629>.
