# Lower bound on the number of networks in a tier

How many unrooted phylogenetic networks on a fixed leaf set lie in a given tier? This page gives a lower bound on the size of a tier $i \ge 1$ in terms of the number of leaves and the tier.

**Setting.** An (unrooted, binary) **phylogenetic network** on a leaf set $X$ with $\ell = |X| \ge 3$ is a connected graph whose vertices have degree 1 or 3, the degree-1 vertices bijectively labelled by $X$. If $N$ has $n$ vertices, then $n = 2(\ell + i - 1)$ for an integer $i \ge 0$, the **tier** (reticulation number) of $N$: the number of edges that must be deleted to obtain a phylogenetic tree. Let $\mathcal N_i(X)$ be the set of tier-$i$ networks, and $|\mathcal N_i(X)|$ its number of elements.

**Theorem.** For $i \ge 1$, $|\mathcal N_i(X)| \ge \dfrac{(\ell+i-3)!}{(i-1)!}$.

## Expansion

The bound is a counting argument. It uses an explicit family of "echidna" networks built from a cycle with pendant leaves, in which distinct sequences of leaf labels and chord positions give non-isomorphic tier-$i$ networks.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Bounds for phylogenetic network space metrics", arXiv:1702.05609 (2017), Corollary 3.4, <https://doi.org/10.48550/arXiv.1702.05609>. Published version: Journal of Mathematical Biology 76 (2017) 1229–1248, <https://doi.org/10.1007/s00285-017-1171-0>.
