# Radius bounds for the perfect phylogeny series

This page asks where the radius of convergence of the generating function that counts rooted binary perfect phylogenies by sample size lies. It compares this radius with the radius of convergence for rooted binary unlabeled trees.

A *rooted binary perfect phylogeny* with sample size $s$ is a rooted binary unlabeled tree with $n \le s$ leaves together with an assignment of a positive integer to each leaf, the integers summing to $s$; the integer at a leaf counts indistinguishable sampled lineages carrying the same haplotype. Two perfect phylogenies are identified if they differ by swapping the two subtrees at a node. Let $b_s$ be the number of rooted binary perfect phylogenies with sample size $s$ (summing over all $n$), and let $B(z) = \sum_{s \ge 1} b_s z^s$. Let $u_n$ be the number of rooted binary unlabeled trees with $n$ leaves (the Wedderburn–Etherington numbers), and let $U(z) = \sum_{n \ge 1} u_n z^n$. Then $\beta$ is the radius of convergence of $B$, and $\rho$ is the radius of convergence of $U$.

**Theorem.** The radius of convergence $\beta$ of $B$ satisfies $1/4 \le \beta \le \rho \approx 0.4027$, where $\rho$ is the radius of convergence for rooted binary unlabeled trees.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Corollary 4 (Section 3).
