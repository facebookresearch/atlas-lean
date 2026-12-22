# Answer size of a connected query on a matching database

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and atom arities $r_1, \dots, r_\ell \ge 1$. Fix an integer $n \ge 1$ and let $I$ be any matching database over $[n]$ of this schema. Then every variable $x_i$ ($i \in \{1, \dots, k\}$) is a key of the answer set $q(I)$: any two answer tuples $\mathbf{a}, \mathbf{b} \in q(I)$ with $a_i = b_i$ satisfy $\mathbf{a} = \mathbf{b}$. In particular,

$$
|q(I)| \le n.
$$

## Depends on

- [Matching databases](../matching-databases.md)
- [Query characteristic](query-characteristic.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Proof depends on

- [Matching condition on a relation](../is-matching.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §2.5, p. 5](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=5).
