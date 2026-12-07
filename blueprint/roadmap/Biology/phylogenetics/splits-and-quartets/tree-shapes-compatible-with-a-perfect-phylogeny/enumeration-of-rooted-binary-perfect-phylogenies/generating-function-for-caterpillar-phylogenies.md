# Generating function for caterpillar phylogenies

For a fixed number of leaves, this page takes the sequence that counts rooted binary perfect phylogenies whose shape is the caterpillar with that many leaves, as the sample size grows. It asks for the generating function of this sequence in closed form.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. A cherry node is an internal node with exactly two descendant leaves. The caterpillar with $n \ge 2$ leaves is the rooted binary unlabeled tree shape with exactly one cherry node. For $n \ge 3$, it is obtained by joining the caterpillar with $n-1$ leaves and a single leaf at a new root. Let $g_{s,n}$ count the rooted binary perfect phylogenies with sample size $s$ whose shape is the caterpillar with $n$ leaves. Then $G_n(z)$ is the formal power series in $z$ whose coefficient of $z^s$ is $g_{s,n}$.

**Proposition.** For every $n \ge 2$,

$$G_n(z) = \sum_{s \ge n} g_{s,n} z^s = \frac{z^n}{(1-z)^n(1+z)}.$$

## Expansion

In a caterpillar the deepest cherry is the only symmetric node, contributing the factor $z^2/((1-z)(1-z^2))$, and each further leaf hung off the spine contributes an independent factor $z/(1-z)$, which yields $G_n$.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 14 (Section 5.1).
