# Count of perfect phylogenies with four leaves

This page asks how many rooted binary perfect phylogenies have exactly four leaves and a given sample size. It gives the answer as a closed formula in the sample size, with separate cases for odd and even sample sizes.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. Let $b_{s,n}$ count them. For a real number $x$, $\lfloor x \rfloor$ is the largest integer at most $x$.

**Proposition.** For every $s \ge 4$,

$$b_{s,4} = \begin{cases} \dfrac{(s-1)(s-3)(5s-1)}{48}, & s \ge 5 \text{ odd},\\[1ex] \dfrac{s(s-2)(5s-11)}{48} + \dfrac12\left\lfloor \dfrac s4 \right\rfloor, & s \ge 4 \text{ even}. \end{cases}$$

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Corollary 9 (Section 4).
