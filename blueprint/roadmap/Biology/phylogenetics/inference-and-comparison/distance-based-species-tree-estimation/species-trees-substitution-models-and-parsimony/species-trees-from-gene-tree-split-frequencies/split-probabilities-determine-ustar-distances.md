# Split probabilities determine USTAR distances

This page concerns which features of a distribution on unrooted gene trees the USTAR dissimilarity uses. It asks whether the probabilities of the separate splits on the gene trees, rather than the full gene tree probabilities, are enough to compute the expected USTAR dissimilarity.

Let $\mathcal X$ be a finite set of taxa, and let each unrooted topological gene tree $T$ have one leaf for each taxon, labelled by that taxon. Give each edge of $T$ length $1$ and let $D_T(a,b)$ be the number of edges on the path between leaves $a$ and $b$. For a distribution $\mu$ on gene trees, the **USTAR dissimilarity** is

$$D = \mathbb E_\mu(D_T) = \sum_T \mu(T)\, D_T.$$

A **split** $A \mid B$ of the leaf set is a bipartition of it into two nonempty sets $A$ and $B$; $A \mid B$ and $B \mid A$ are the same split. A gene tree $T$ **displays** $A \mid B$ when deleting one edge of $T$ separates its leaves into $A$ and $B$. The **split probability** of $A \mid B$ is

$$\mathbb P_\mu(A \mid B) = \sum_{T \text{ displaying } A \mid B} \mu(T).$$

**Theorem.** For any gene-tree distribution $\mu$, the split probabilities $\mathbb P_\mu(A \mid B)$ over all bipartitions $A \mid B$ of the leaf set determine $\mathbb E_\mu(D_T)$.

## Expansion

Every edge of $T$ is a split, so for $a \ne b$, $D_T(a,b) = 2 + \#\{\text{nontrivial splits of } T \text{ separating } a \text{ and } b\}$; taking expectations writes $D$ as a linear function of the split probabilities.

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species Tree Inference from Gene Splits by Unrooted STAR Methods", IEEE/ACM Transactions on Computational Biology and Bioinformatics 15 (2018), 337–342, <https://doi.org/10.1109/tcbb.2016.2604812>. Published version of arXiv:1604.05364, cited next; locators there refer to the arXiv version.
- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, "Species tree inference from gene splits by Unrooted STAR methods", arXiv (2016). Theorem 5.1. <https://doi.org/10.48550/arXiv.1604.05364>
