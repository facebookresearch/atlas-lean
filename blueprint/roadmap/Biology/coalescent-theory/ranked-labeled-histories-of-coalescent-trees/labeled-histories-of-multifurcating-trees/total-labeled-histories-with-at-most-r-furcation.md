# Total labeled histories with at-most-r-furcation

This page fixes a bound $r \ge 2$ and counts all labeled histories without simultaneous events, taken together over all at-most-$r$-furcating labeled topologies on $n$ labeled leaves. It asks how this total relates to the totals for fewer leaves.

**Setting.** A rooted leaf-labeled tree is *at-most-$r$-furcating* if every internal node has between $2$ and $r$ children. A *labeled history* of a labeled topology $T$ is a linear ordering of its internal nodes compatible with ancestry, that is, a linear extension of the poset of internal nodes ordered by descent (without simultaneity). Equivalently, it is a bijection $f$ from the internal nodes of $T$ to $\{1, \dots, w\}$, where $w$ is the number of internal nodes of $T$, such that $f(u) < f(v)$ whenever $u \neq v$ and $u$ is descended from $v$. Here $\binom{n}{i}$ is the binomial coefficient, and $\min\{n, r\}$ is the smaller of $n$ and $r$.

**Proposition.** Without simultaneous events, the total number $A_r(n)$ of labeled histories over all at-most-$r$-furcating labeled topologies on $n$ leaves satisfies $A_r(1) = 1$ and

$$A_r(n) = \sum_{i=2}^{\min\{n, r\}} \binom{n}{i} A_r(n + 1 - i), \qquad n \ge 2 .$$

## Depends on

- [Linear extensions of a finite poset](../../../../Combinatorics/partially-ordered-sets/linear-extensions-of-posets/linear-extensions.md)

## Proof depends on

None.

## Related topics

- [Number of ranked labeled histories](../card-ranked-history.md): the bifurcating case $r = 2$.

## Proof idea

Reading a history backwards from the leaves, the most recent event merges $i$ of the $n$ current lineages into one, leaving $n + 1 - i$ lineages. Summing over $i \le r$ gives the recursion for $A_r$, which for $r = 2$ reduces to $A_2(n) = n!(n-1)!/2^{n-1}$.

## Sources

- E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled topologies with multifurcation", Discrete Applied Mathematics 391 (2026), 192–203, <https://doi.org/10.1016/j.dam.2026.04.032>. Numbering as in the preprint arXiv:2511.16799v1, <https://arxiv.org/abs/2511.16799v1>: Proposition 1 (Section 3.1.1).
