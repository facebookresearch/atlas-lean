# Exact fit of the expected USTAR dissimilarity

This page concerns the USTAR dissimilarity, the mean over gene trees of leaf-to-leaf path lengths on unrooted gene trees with unit edge lengths. It asks how this mean relates to the species tree when the gene trees arise under the multispecies coalescent.

Let $\sigma = (\psi,\lambda)$ be a species tree on taxa $\mathcal X$ (a rooted topological tree, not necessarily binary, with leaves bijectively labelled by $\mathcal X$) with topology $\psi$ and positive internal edge lengths $\lambda$ (coalescent units), and let gene trees arise under the multispecies coalescent on $\sigma$. Each gene tree has one leaf for each taxon, labelled by that taxon. Give each edge of an unrooted topological gene tree $T$ length $1$ and let $D_T(a,b)$ be the number of edges on the path between leaves $a$ and $b$. For a distribution $\mu$ on gene trees, the **USTAR dissimilarity** is

$$D = \mathbb E_\mu(D_T) = \sum_T \mu(T)\, D_T.$$

Write $\mathbb P_\sigma$ for the distribution on unrooted topological gene trees that the multispecies coalescent on $\sigma$ gives, and $\mathbb E_\sigma$ for the expectation when $\mu = \mathbb P_\sigma$. A dissimilarity on $\mathcal X$ is a **tree metric** if it equals the leaf-to-leaf path length in an unrooted tree with leaves labelled by $\mathcal X$ and positive internal edge lengths; that tree is its tree.

**Theorem.** Under the multispecies coalescent on $\sigma$, $D = \mathbb E_\sigma(D_T)$ is a tree metric whose tree has the unrooted topology of $\psi$.

## Expansion

Rooting each gene tree splits its internode distances into internal and pendant parts, giving $D_T = D^r_{T^r} + D^{up}_T - D^{rp}_{T^r}$, where $D^r_{T^r}$ is the rooted STAR distance. The expected STAR distances fit the species tree, and the correction terms are leaf-additive, so the expected USTAR dissimilarity still satisfies the four-point condition with the splits of $\psi$.

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species Tree Inference from Gene Splits by Unrooted STAR Methods", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 337–342, <https://doi.org/10.1109/tcbb.2016.2604812>. Published version of arXiv:1604.05364, cited next; locators there refer to the arXiv version.
- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species tree inference from gene splits by Unrooted STAR methods", arXiv (2016). Theorem 4.2. <https://doi.org/10.48550/arXiv.1604.05364>
