# Total labeled histories with simultaneous events

This page fixes a bound $r \ge 2$ and counts all labeled histories in which several internal nodes may share a time, taken together over all at-most-$r$-furcating labeled topologies on $n$ labeled leaves. It asks how this total relates to the totals for fewer leaves.

**Setting.** A rooted leaf-labeled tree is *at-most-$r$-furcating* if every internal node has between $2$ and $r$ children. With simultaneity allowed, several internal nodes may share a time rank. An *event* is a set of internal nodes with the same time. If a labeled topology $T$ has $z$ events, a labeled history of $T$ is a surjective map $f$ from the internal nodes of $T$ onto $\{1, \dots, z\}$ such that $f(u) < f(v)$ whenever $u \neq v$ and $u$ is descended from $v$. $S_r(n)$ is the total number of such labeled histories over all at-most-$r$-furcating labeled topologies on $n$ leaves.

Read backwards in time from the $n$ leaf lineages, the *most recent event* is the one with rank $1$. An internal node with $j$ children merges $j$ lineages into one and is a *$j$-merger*. The sum below runs over vectors $(x_2, \dots, x_r)$ of nonnegative integers, and $\sum_j j x_j$ means $\sum_{j=2}^r j x_j$.

**Proposition.** With simultaneous events, the total number $S_r(n)$ satisfies $S_r(1) = 1$ and, for $n \ge 2$,

$$S_r(n) = \sum_{\substack{(x_2, \dots, x_r):\ 2 \le \sum_j j x_j \le n}} \frac{n!}{\bigl[\prod_{j=2}^r (j!)^{x_j} x_j!\bigr]\,\bigl(n - \sum_j j x_j\bigr)!}\; S_r\Bigl(n - \sum_{j=2}^r (j-1) x_j\Bigr),$$

where $x_j$ is the number of simultaneous $j$-mergers in the most recent event.

## Depends on

None.

## Proof depends on

None.

## Proof idea

With simultaneity, the most recent event is a set of disjoint mergers whose multiset of sizes is counted by the multinomial coefficient.

## Sources

- E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled topologies with multifurcation", Discrete Applied Mathematics 391 (2026), 192–203, <https://doi.org/10.1016/j.dam.2026.04.032>. Numbering as in the preprint arXiv:2511.16799v1, <https://arxiv.org/abs/2511.16799v1>: Section 3.2.1, the proposition on the total number $S_r(n)$ of tie-permitting labeled histories.
