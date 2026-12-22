# Expected answer bound for deterministic one-round MPC algorithms

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, no repeated variables within any atom ($|\mathrm{vars}(S_j)| = r_j$), and every atom of arity $r_j \ge 2$ (no unary relations). Let $\tau^*(q)$ be the fractional vertex covering number of $q$, and fix a space exponent $0 \le \varepsilon < 1 - 1/\tau^*(q)$ and a load constant $c > 0$.

Then there exists a constant $g_{q, c} > 0$, depending only on $q$ and $c$, such that for every domain size $n \ge 2$, every integer $p \ge 1$, and every deterministic one-round algorithm $A$ in the input-server $\mathrm{MPC}(\varepsilon)$ model on $p$ servers with per-server load bound $L \le c\, M / p^{1-\varepsilon}$ (where $M = \sum_{j=1}^\ell (r_j - 1)\log_2(n!)$ bits is the matching-database entropy, or $M = \sum_{j=1}^\ell r_j n \lceil\log_2 n\rceil$ bits is the tuple-encoding size; the constant $g_{q, c}$ depends on which of the two is used) that outputs only valid answers ($A(I) \subseteq q(I)$ for every matching database $I$ over $[n]$), the expected number of answers reported by $A$ over a uniformly random matching database $I$ on $[n]$ satisfies

$$
\mathbb{E}\bigl[|A(I)|\bigr] \le \frac{g_{q, c}}{p^{\tau^*(q)(1-\varepsilon) - 1}} \cdot \mathbb{E}\bigl[|q(I)|\bigr] = O\!\left(\frac{\mathbb{E}[|q(I)|]}{p^{\tau^*(q)(1-\varepsilon) - 1}}\right).
$$

## Depends on

- [MPC(eps) model](../mpc-model.md)
- [Matching databases](../matching-databases.md)
- [Uniform sampling of matching databases](../map-independent-permutations.md)
- [Query hypergraph and fractional vertex covering number](../query-hypergraph-and-fractional-vertex-covering-number.md)
- [Query characteristic](query-characteristic.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Proof depends on

- [Expected answer count of a connected query on a random matching database](expected-answers-matching-database.md)
- [Knowledge bound for one matching relation from a bounded-length message](matching-relation-knowledge-bound.md)
- [Knowledge bound for a query on a random matching database](query-knowledge-bound-matching-database.md)

## Remarks

The source's claims beyond the statement above. The source states that its lower bounds, proved with one input server per relation, carry over to the standard MPC model, in which the input starts evenly distributed among the $p$ servers, by simulating the algorithm on an initial block partition that assigns the first $p/\ell$ servers to $S_1$, the next $p/\ell$ servers to $S_2$, and so on (§2.4, sheet 5 of the authors' copy).

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2, Theorem 3.3 and Lemma 3.6, pp. 6–7](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=6).
- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, [arXiv:1306.5972v1, §3, p. 10 and footnote 3, p. 12](https://arxiv.org/pdf/1306.5972v1#page=10) (explicit no-unary-relations assumption) and [§3.2.1–3.2.2, Lemmas 3.6 and 3.7, pp. 13–17](https://arxiv.org/pdf/1306.5972v1#page=13).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2, Theorem 4.2.1, pp. 36–37](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=46) (equal-cardinality case with arities at least $2$).
