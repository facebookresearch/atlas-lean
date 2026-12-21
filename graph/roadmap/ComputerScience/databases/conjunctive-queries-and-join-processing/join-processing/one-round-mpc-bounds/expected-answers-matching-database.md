# Expected answer count of a connected query on a random matching database

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and atom arities $r_1, \dots, r_\ell \ge 1$. Let $r = \sum_{j=1}^\ell r_j$ be the total arity and let $\chi(q) = k + \ell - r - 1$ be the characteristic of $q$. Fix an integer $n \ge 1$ and let $I = (S_1, \dots, S_\ell)$ be drawn uniformly at random from the matching databases over $[n]$ of this schema (equivalently, each $S_j$ is independently a uniformly random $r_j$-dimensional matching on $[n]$). Then the expected number of answers to $q$ on $I$ is

$$
\mathbb{E}\bigl[|q(I)|\bigr] = n^{1 + \chi(q)} = n^{k + \ell - r}.
$$

## Depends on

- [Matching databases](../matching-databases.md)
- [Uniform sampling of matching databases](../map-independent-permutations.md)
- [Query characteristic](query-characteristic.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Proof depends on

- [Probability of one matching database](../uniform-matching-database-apply.md)
- [Rows of a permutation-encoded relation](../mem-permutation-equiv-iff.md)
- [Independent column permutations](../independent-permutations.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2, Lemma 3.4, p. 6](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=6).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2, Lemma 4.2.2, p. 37](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=47) (case $m_1 = \cdots = m_\ell = n$, stated with the opposite sign convention for $\chi(q)$).
