# Caterpillar recursion for perfect phylogenies

This page counts rooted binary perfect phylogenies whose underlying tree is a caterpillar. It asks how the count for the caterpillar with a given number of leaves can be computed from the counts for the caterpillar with one leaf fewer.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. A cherry node is an internal node with exactly two descendant leaves. The caterpillar with $n \ge 2$ leaves is the rooted binary unlabeled tree shape with exactly one cherry node. For $n \ge 3$, it is obtained by joining the caterpillar with $n-1$ leaves and a single leaf at a new root. Let $g_{s,n}$ count the rooted binary perfect phylogenies with sample size $s$ whose shape is the caterpillar with $n$ leaves. In the sum, $i$ is the sample size carried by the subtree that is the caterpillar with $n-1$ leaves. For a real number $x$, $\lfloor x \rfloor$ is the largest integer at most $x$.

**Proposition.** For caterpillars, $g_{s,2} = \lfloor s/2 \rfloor$, $g_{s,n} = \sum_{i=n-1}^{s-1} g_{i,n-1}$ for $s \ge n \ge 3$.

## Expansion

The recursion comes from decomposing at the root. For $n = 2$ the two leaf values form an unordered pair of positive integers summing to $s$, giving $\lfloor s/2 \rfloor$.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 11 (Section 5.1).
