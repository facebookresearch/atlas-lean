# Binary perfect phylogeny generating function

This page is about the ordinary generating function of the number of rooted binary perfect phylogenies by sample size, and the functional equation that this generating function satisfies.

A *rooted binary perfect phylogeny* with sample size $s$ is a rooted binary unlabeled tree with $n \le s$ leaves together with an assignment of a positive integer to each leaf, the integers summing to $s$; the integer at a leaf counts indistinguishable sampled lineages carrying the same haplotype. Two perfect phylogenies are identified if they differ by swapping the two subtrees at a node. Let $b_s$ be the number of rooted binary perfect phylogenies with sample size $s$ (summing over all $n$). Let $B(z) = \sum_{s \ge 1} b_s z^s$ be its generating function, and let $B(z^2) = \sum_{s \ge 1} b_s z^{2s}$.

**Proposition.** $B(z) = \sum_{s \ge 1} b_s z^s$ satisfies

$$B(z) = \tfrac12 B(z)^2 + \tfrac12 B(z^2) + \frac{z}{1-z}.$$

## Expansion

The functional equation is the standard Pólya-type equation for unordered binary trees with the leaf generating function replaced by $z/(1-z)$ (a leaf of any positive size).

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 2 (Section 3).
