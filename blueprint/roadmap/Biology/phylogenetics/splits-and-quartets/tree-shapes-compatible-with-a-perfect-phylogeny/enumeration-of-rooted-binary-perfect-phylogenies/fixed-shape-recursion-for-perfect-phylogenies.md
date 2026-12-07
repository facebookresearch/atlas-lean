# Fixed-shape recursion for perfect phylogenies

This page counts rooted binary perfect phylogenies whose underlying tree has a given unlabeled shape. It asks how the count for a shape and a sample size can be computed from the counts for the two subtrees at the root of that shape.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. Its shape is that rooted binary unlabeled tree, without the leaf values. For a rooted binary unlabeled tree shape $T$, let $|T|$ be its number of leaves. Let $N_{s,T}$ count the rooted binary perfect phylogenies with sample size $s$ whose shape is $T$, with $N_{s,T} = 0$ when $s < |T|$ or when $s$ is not an integer. When $|T| \ge 2$, $T_\ell$ and $T_r$ are the shapes of the left and right subtrees at the root of $T$. Here $T_\ell = T_r$ means that they have the same unlabeled shape. In the sums, $i$ is the sample size carried by the subtree of shape $T_\ell$. The factor $\mathbf{1}\{s \text{ even}\}$ is $1$ when $s$ is even and $0$ otherwise.

**Proposition.** If $T$ has one leaf and $s \ge 1$ is an integer, $N_{s,T} = 1$. If $T$ has root subtrees $T_\ell, T_r$ and $s \ge |T| \ge 2$,

$$N_{s,T} = \begin{cases} \displaystyle\sum_{i=|T_\ell|}^{s-|T_r|} N_{i,T_\ell}\,N_{s-i,T_r}, & T_\ell \neq T_r,\\[1ex] \displaystyle\sum_{i=|T_\ell|}^{s-|T_r|} \tfrac12 N_{i,T_\ell}\,N_{s-i,T_r} + \tfrac12 N_{s/2,T_\ell}\,\mathbf{1}\{s \text{ even}\}, & T_\ell = T_r. \end{cases}$$

## Expansion

The recursion comes from decomposing at the root. When $T_\ell = T_r$, it halves to correct for the unordered pair of root subtrees, and the diagonal term restores the symmetric configurations, which are counted only once.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 15 (Section 5).
