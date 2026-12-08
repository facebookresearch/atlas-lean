# Many-taxon lower bound for ASTRAL

This page asks whether some species trees with many leaves make exact ASTRAL likely to fail unless the number of gene trees grows with the number of leaves. The gene trees are independent and error-free under the multispecies coalescent, and the shortest branch is short.

Let a species tree on $n$ leaves have shortest branch length $f$ (in coalescent units) when viewed as an unrooted tree, the two root branches merged into one, and let $m$ unrooted gene trees be drawn independently under the multispecies coalescent and observed without error. **ASTRAL\*** is the exact version of ASTRAL: it returns an unrooted species tree maximizing the total number of gene-tree quartets it displays (the sum, over all four-taxon subsets of the leaves, of the number of gene trees whose induced quartet agrees with it). ASTRAL\* reconstructs the wrong tree when it returns a tree other than the true species tree. Here $\rho$ and $a$ are numbers in $(0,1)$, $f_0$ and $n_0$ are constants that depend on $\rho$ and $a$, and $\log$ is the natural logarithm.

**Theorem.** (Lower bound, many taxa) For every $\rho, a \in (0,1)$ there are $f_0, n_0$ such that for all $n \ge n_0$ and $f \le f_0$ there is a species tree with $n$ leaves and shortest branch $f$ for which ASTRAL\* with $m \le \frac{a}{5}\,\frac{\log n}{f^2}$ gene trees reconstructs the wrong tree with probability at least $1 - \rho$.

## Expansion

For many taxa, a caterpillar-like tree contains $\Theta(n)$ nearly independent short-branch quartets, and the maximum of that many weakly correlated fluctuations forces $m = \Omega(f^{-2}\log n)$.

## Sources

- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species Tree Estimation Using ASTRAL: How Many Genes Are Enough?", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 1738–1747, <https://doi.org/10.1109/tcbb.2017.2757930>. Published version of arXiv:1704.06831, cited next; locators there refer to the arXiv version.
- Shubhanshu Shekhar, Sebastien Roch, Siavash Mirarab, "Species tree estimation using ASTRAL: how many genes are enough?", arXiv (2017). Theorem 2.3. <https://doi.org/10.48550/arXiv.1704.06831>
