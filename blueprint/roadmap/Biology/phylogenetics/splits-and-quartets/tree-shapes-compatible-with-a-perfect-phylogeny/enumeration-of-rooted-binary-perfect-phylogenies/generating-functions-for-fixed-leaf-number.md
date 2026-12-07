# Generating functions for fixed leaf number

For each number of leaves, this page takes the sequence that counts rooted binary perfect phylogenies with that many leaves as the sample size grows. It asks how the generating functions of these sequences are related to one another.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. For integers $s, n \ge 1$, let $b_{s,n}$ count them, with $b_{s,n} = 0$ for $s < n$. For each integer $n \ge 1$, $B_n(z)$ is the formal power series in $z$ whose coefficient of $z^s$, for each integer $s \ge 1$, is $b_{s,n}$, and whose constant term is $0$. The series $B_{n/2}(z^2)$ is $B_{n/2}$ with $z^2$ put in place of $z$.

**Proposition.** For every integer $n \ge 2$, the generating functions $B_n(z) = \sum_{s \ge 1} b_{s,n} z^s$ satisfy $B_1(z) = z/(1-z)$ and $B_n(z) = \sum_{j=1}^{n-1}\tfrac12 B_{n-j}(z)B_j(z) + \tfrac12 B_{n/2}(z^2)$ (last term only for even $n$).

## Expansion

The recursion comes from decomposing at the root and halving to correct for the unordered pair of root subtrees. The term $\tfrac12 B_{n/2}(z^2)$ restores the symmetric configurations, which are counted only once.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 10 (Section 4).
