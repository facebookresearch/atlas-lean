# Labeled histories of at-most-r-furcating trees

**Setting.** Fix a nonnegative integer $r$. A labeled topology $T$ is a rooted tree on $n \ge 1$ distinct leaf labels, with unordered children and at least two children per internal node. It is *at-most-$r$-furcating* if each internal node has at most $r$ children.

Without simultaneous events, a [labeled history](../labeled-histories.md) of $T$ is a [linear extension](../../../../Combinatorics/partially-ordered-sets/linear-extensions-of-posets/linear-extensions.md) of its internal nodes, with descendants before ancestors. With simultaneous events permitted, a history assigns ranks $0, \ldots, z-1$ to those nodes, using every rank and giving each proper descendant a strictly smaller rank than its ancestor. Incomparable nodes may share a rank. The count includes all possible numbers $z$ of events, including $z=0$ for a single leaf.

**Theorem.**

1. Without simultaneous events, the total number $A_r(n)$ of labeled histories over all at-most-$r$-furcating labeled topologies on $n$ leaves satisfies $A_r(1) = 1$ and

    $$A_r(n) = \sum_{i=2}^{\min\{n, r\}} \binom{n}{i} A_r(n + 1 - i), \qquad n \ge 2 .$$

2. Without simultaneous events, a fixed labeled topology $T$ with $n \ge 2$ leaves has

    $$N(T) = \frac{w(T)!}{\prod_{v \in V^0(T)} w(v)}$$

    labeled histories, where $V^0(T)$ is the set of internal nodes, $w(T)=|V^0(T)|$ and $w(v)$ is the number of internal nodes in the subtree rooted at $v$ (including $v$).

3. With simultaneous events permitted, the total number $S_r(n)$ of histories over the same topologies as in item 1 satisfies $S_r(1) = 1$ and, for $n \ge 2$,

    $$S_r(n) = \sum_{\substack{(x_2, \dots, x_r):\ 2 \le \sum_j j x_j \le n}} \frac{n!}{\bigl[\prod_{j=2}^r (j!)^{x_j} x_j!\bigr]\,\bigl(n - \sum_j j x_j\bigr)!}\; S_r\Bigl(n - \sum_{j=2}^r (j-1) x_j\Bigr),$$

    where the sum runs over tuples of nonnegative integers and $x_j$ counts the simultaneous $j$-mergers in the most recent event, for $2 \le j \le r$.

For $r<2$ the sums in items 1 and 3 are empty.

## Related topics

- [Number of ranked labeled histories](../card-ranked-history.md): the bifurcating case $r = 2$ of item 1.

## Sources

- E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled topologies with multifurcation", Discrete Applied Mathematics 391 (2026), 192–203, <https://doi.org/10.1016/j.dam.2026.04.032>. Numbering as in the preprint arXiv:2511.16799v1, <https://arxiv.org/abs/2511.16799v1>: Propositions 1, 2 and 10.
