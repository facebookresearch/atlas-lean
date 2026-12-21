# Knowledge bound for a query on a random matching database

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, and no repeated variables within any atom, so that each atom $S_j$ has arity $r_j = |\mathrm{vars}(S_j)| \ge 1$. Let $\tau^*(q)$ be the fractional vertex covering number of $q$ and let $\chi(q)$ be its characteristic.

Fix an integer $n \ge 1$ and a real number $f \ge 0$, and let $I = (S_1, \dots, S_\ell)$ be drawn uniformly at random from the space $\mathcal{D}_n$ of matching databases over $[n]$ of this schema. For each $j \in \{1, \dots, \ell\}$, let $m_j$ be a deterministic message function depending only on the relation $S_j$, and write $m(I) = (m_1(S_1), \dots, m_\ell(S_\ell))$. For each message $v_j$ in the image of $m_j$, let

$$
K^{(j)}_{v_j} = \bigl\{t \in [n]^{r_j} \mid \forall S'_j \in \mathcal{M}_{n,r_j},\; m_j(S'_j) = v_j \implies t \in S'_j\bigr\}
$$

be the set of tuples of the $j$-th relation known from $v_j$ (where $\mathcal{M}_{n,r_j}$ is the space of $r_j$-dimensional matching relations on $[n]$), and for each message tuple $v = (v_1, \dots, v_\ell)$ in the image of $m$, let

$$
K_v(q) = \bigl\{\mathbf{a} \in [n]^k \mid \forall I' \in \mathcal{D}_n,\; m(I') = v \implies \mathbf{a} \in q(I')\bigr\}
$$

be the set of query answers known from $v$. If $\mathbb{E}\bigl[|K^{(j)}_{m_j(S_j)}|\bigr] \le f \cdot n$ for every $j \in \{1, \dots, \ell\}$, then

$$
\mathbb{E}\bigl[|K_{m(I)}(q)|\bigr] \le f^{\tau^*(q)} \cdot n^{1 + \chi(q)} = f^{\tau^*(q)} \cdot \mathbb{E}\bigl[|q(I)|\bigr].
$$

## Depends on

- [Matching databases](../matching-databases.md)
- [Uniform sampling of matching databases](../map-independent-permutations.md)
- [Query hypergraph and fractional vertex covering number](../query-hypergraph-and-fractional-vertex-covering-number.md)
- [Query characteristic](query-characteristic.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Proof depends on

- [Expected answer count of a connected query on a random matching database](expected-answers-matching-database.md)
- [Friedgut's inequality for fractional edge covers](friedgut-hypergraph-inequality.md)
- [Is Fractional Edge Packing](../is-fractional-edge-packing.md)
- [Fractional Edge Packing Values](../fractional-edge-packing-values.md)
- [Strong linear programming duality](../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2.2, Lemmas 3.8, 3.9 and 3.10, pp. 7–8](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=7).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2.2, Lemmas 4.2.8 and 4.2.9 and eq. (4.7), pp. 43–45](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=53).
