# Query characteristic

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and atom arities $r_1, \dots, r_\ell \ge 1$, where each $\bar{x}_j$ is an $r_j$-tuple of variables from $\{x_1, \dots, x_k\}$ and every variable $x_i$ occurs in at least one atom. Let $r = \sum_{j=1}^\ell r_j$ be the sum of the arities of all atoms.

The query hypergraph of $q$ has vertex set $\{x_1, \dots, x_k\}$ and one hyperedge $\mathrm{vars}(S_j) \subseteq \{x_1, \dots, x_k\}$ for each atom $S_j$ ($j \in \{1, \dots, \ell\}$). Two variables are adjacent when some atom contains both of them. The **connected components** of $q$ are the connected components of its query hypergraph (maximal connected subqueries), and $q$ is **connected** when it has a single connected component ($c = 1$).

The **characteristic** of $q$ (in the sign convention of Beame, Koutris and Suciu, PODS 2013) is the integer

$$
\chi(q) = k + \ell - r - c,
$$

where $c \ge 1$ is the number of connected components of $q$. For a connected query, $\chi(q) = k + \ell - r - 1$.

## Depends on

- [Query](../../conjunctive-queries/query.md)
- [Hypergraph Vertices](../hypergraph-vertices.md)
- [Hypergraph Edges](../hypergraph-edges.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §2.3, p. 4](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=4).
