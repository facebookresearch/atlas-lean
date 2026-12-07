# Statistical consistency of USTAR methods

This page concerns USTAR methods, which apply a distance-based tree-building method to the mean of unit-edge-length path distances over a sample of unrooted gene trees. It asks whether such a method recovers the unrooted species tree topology as the number of gene trees grows under the multispecies coalescent.

Let $\sigma = (\psi,\lambda)$ be a species tree on taxa $\mathcal X$ (a rooted topological tree with leaves bijectively labelled by $\mathcal X$) with topology $\psi$ and positive internal edge lengths $\lambda$ (coalescent units), and let gene trees arise under the multispecies coalescent on $\sigma$. Each gene tree has one leaf for each taxon, labelled by that taxon. The species tree $\sigma$ is **binary** if $\psi$ is binary and all internal edge lengths are positive.

Give each edge of an unrooted topological gene tree $T$ length $1$ and let $D_T(a,b)$ be the number of edges on the path between leaves $a$ and $b$. For a distribution $\mu$ on gene trees, the **USTAR dissimilarity** is

$$D = \mathbb E_\mu(D_T) = \sum_T \mu(T)\, D_T,$$

estimated by the mean of the $D_T$ over a sample of gene trees. Here $M$ is a tree-building method that takes a dissimilarity on $\mathcal X$ and returns an unrooted topological tree on $\mathcal X$. A USTAR method, written USTAR/$M$, applies $M$ to $D$; with $M$ = neighbor joining this is $\mathrm{NJ}_{st}$.

A dissimilarity is a **tree metric** if it equals the leaf-to-leaf path length in an unrooted tree with positive internal edge lengths; a tree **fits** it when it is such a tree. $M$ is **continuous at tree metrics of binary trees** when, applied to a small enough perturbation of the tree metric of a binary tree, it returns the correct topology and edge lengths close to those of that tree metric. An estimator of the unrooted species tree topology is **statistically consistent** when, with probability $1$, it returns the unrooted topology of $\psi$ as the number of sampled gene trees increases to infinity.

**Theorem.** If $\sigma$ is binary and $M$ returns the unique tree fitting any tree metric and is continuous at tree metrics of binary trees, then USTAR/$M$ is a statistically consistent estimator of the unrooted species tree topology from gene trees.

This covers neighbor joining, so $\mathrm{NJ}_{st}$ is consistent for any number of taxa.

## Expansion

By [Exact fit of the expected USTAR dissimilarity](exact-fit-of-the-expected-ustar-dissimilarity.md), the expected USTAR dissimilarity is a tree metric whose tree has the unrooted topology of $\psi$. Continuity of $M$ at binary tree metrics and the law of large numbers for the empirical mean of $D_T$ then give consistency.

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species Tree Inference from Gene Splits by Unrooted STAR Methods", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 337–342, <https://doi.org/10.1109/tcbb.2016.2604812>. Published version of arXiv:1604.05364, cited next; locators there refer to the arXiv version.
- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species tree inference from gene splits by Unrooted STAR methods", arXiv (2016). Theorem 4.1, with the remark after it on USTAR/NJ; abstract (page 1). <https://doi.org/10.48550/arXiv.1604.05364>
