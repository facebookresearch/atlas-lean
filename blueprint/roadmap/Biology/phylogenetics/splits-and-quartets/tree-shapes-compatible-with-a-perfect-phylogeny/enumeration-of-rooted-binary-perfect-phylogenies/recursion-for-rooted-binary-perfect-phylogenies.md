# Recursion for rooted binary perfect phylogenies

This page is about counting rooted binary perfect phylogenies of a given sample size. It gives a recursion for this count, found by splitting a perfect phylogeny at its root into two smaller ones.

A *rooted binary perfect phylogeny* with sample size $s$ is a rooted binary unlabeled tree with $n \le s$ leaves together with an assignment of a positive integer to each leaf, the integers summing to $s$; the integer at a leaf counts indistinguishable sampled lineages carrying the same haplotype. Two perfect phylogenies are identified if they differ by swapping the two subtrees at a node. Let $b_s$ be the number of rooted binary perfect phylogenies with sample size $s$ (summing over all $n$), with $b_0 = 0$, $b_1 = 1$. Write $\mathbf{1}\{s \text{ even}\}$ for $1$ when $s$ is even and $0$ when $s$ is odd.

**Proposition.** For $s \ge 2$,

$$b_s = 1 + \sum_{i=1}^{s-1} \tfrac12\, b_{s-i}\, b_i + \tfrac12\, b_{s/2}\,\mathbf{1}\{s \text{ even}\},$$

the leading $1$ counting the single-leaf tree with value $s$.

## Expansion

A perfect phylogeny with more than one leaf splits at the root into an unordered pair of perfect phylogenies with sample sizes $i$ and $s-i$; ordered pairs are counted twice except when both subtrees coincide, which is possible only for $i = s/2$, hence the $\tfrac12$ terms.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 1 (Section 3).
