# Bounds on the minimal decisive quadruple count

This page asks for the least number of quadruples of taxa that a phylogenetically decisive collection of taxon sets on $n$ taxa must contain, and it gives a range for that number.

**Setting.** Let $X$ be a set of $n$ taxa and $\mathcal S = \{Y_1,\dots,Y_k\}$ a collection of subsets of $X$ (the taxon sets of the available loci). A binary phylogenetic $X$-tree is an unrooted tree whose leaves are labelled one-to-one by the taxa of $X$ and whose inner vertices all have degree 3. For $Y \subseteq X$, $T|_Y$ is the tree obtained from $T$ by deleting the taxa of $X \setminus Y$ and suppressing the resulting vertices of degree 2. $\mathcal S$ is **phylogenetically decisive** if for every binary phylogenetic $X$-tree $T$, the restrictions $T|_{Y_1},\dots,T|_{Y_k}$ determine $T$uniquely, i.e. $T$ is the only binary phylogenetic $X$-tree with these restrictions. A quadruple in $\mathcal S$ is a 4-subset of $X$ contained in some $Y_j$.

**Theorem.** For $n \ge 6$, the minimal number $\hat k(n)$ of quadruples in a phylogenetically decisive collection satisfies

$$\left\lceil \tfrac14\tbinom n3 \right\rceil + 2 \;\le\; \hat k(n) \;\le\; \tbinom{n-1}{3} - 1 .$$

## Sources

- Mareike Fischer, Janne Pott, "Perfect taxon sampling and fixing taxon traceability: Introducing a class of phylogenetically decisive collections of taxon sets", arXiv (2012). Theorem 3.20. <https://doi.org/10.48550/arXiv.1206.3472>. Published version: Bulletin of Mathematical Biology 87(7) (2025), article 94, <https://doi.org/10.1007/s11538-025-01457-7>; the locator refers to the arXiv version.
