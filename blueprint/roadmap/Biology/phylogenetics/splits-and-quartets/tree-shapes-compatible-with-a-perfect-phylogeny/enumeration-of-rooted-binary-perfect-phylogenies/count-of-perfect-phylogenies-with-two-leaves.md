# Count of perfect phylogenies with two leaves

This page asks how many rooted binary perfect phylogenies have exactly two leaves and a given sample size. It gives the answer as a closed formula in the sample size.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. Let $b_{s,n}$ count them. For a real number $x$, $\lfloor x \rfloor$ is the largest integer at most $x$.

**Proposition.** For $s \ge 2$, $b_{s,2} = \left\lfloor \frac s2 \right\rfloor$.

## Expansion

For $n = 2$ the two leaf values form an unordered pair of positive integers summing to $s$, giving $\lfloor s/2 \rfloor$.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Corollary 7 (Section 4).
