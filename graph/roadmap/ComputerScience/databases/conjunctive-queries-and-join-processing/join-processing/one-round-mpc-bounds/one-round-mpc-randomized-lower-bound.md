# One-round MPC lower bound for randomized algorithms

Let $q(x_1, \dots, x_k) = S_1(\bar{x}_1), \dots, S_\ell(\bar{x}_\ell)$ be a connected, full, self-join-free conjunctive query with $k \ge 1$ distinct variables, $\ell \ge 1$ atoms, no constants, no repeated variables within any atom ($|\mathrm{vars}(S_j)| = r_j$), and every atom of arity $r_j \ge 2$ (no unary relations). Let $\tau^*(q)$ be the fractional vertex covering number of $q$ and let $\chi(q)$ be its characteristic. Fix a space exponent $0 \le \varepsilon < 1 - 1/\tau^*(q)$ and a load constant $c > 0$.

Then there exists a constant $g_{q, c} > 0$, depending only on $q$ and $c$, such that for every domain size $n \ge 2$, every integer $p \ge 1$, and every randomized one-round algorithm $A$ in the input-server $\mathrm{MPC}(\varepsilon)$ model on $p$ servers with per-server load bound $L \le c\, M / p^{1-\varepsilon}$ (where $M = \sum_{j=1}^\ell (r_j - 1)\log_2(n!)$ bits or $M = \sum_{j=1}^\ell r_j n \lceil\log_2 n\rceil$ bits; the constant $g_{q, c}$ depends on which of the two is used) that outputs only valid answers ($A(I) \subseteq q(I)$ for every matching database $I$ over $[n]$ and every outcome of the shared randomness), there exists a matching database $I$ on $[n]$ on which $A$ fails to output $q(I)$ with probability at least

$$
\left(1 - \frac{g_{q, c}}{p^{\tau^*(q)(1-\varepsilon) - 1}}\right) n^{\chi(q)}.
$$

In particular, for sufficiently large $p$ (as $p = \omega(1)$), the failure probability on that matching database is $\Omega(n^{\chi(q)}) = n^{-O(1)}$.

## Depends on

- [MPC(eps) model](../mpc-model.md)
- [Matching databases](../matching-databases.md)
- [Query hypergraph and fractional vertex covering number](../query-hypergraph-and-fractional-vertex-covering-number.md)
- [Query characteristic](query-characteristic.md)
- [Answers](../../conjunctive-queries/answers-2.md)

## Proof depends on

- [Expected answer bound for deterministic one-round MPC algorithms](one-round-mpc-expected-answers-lower-bound.md)
- [Expected answer count of a connected query on a random matching database](expected-answers-matching-database.md)
- [Answer size of a connected query on a matching database](connected-query-answer-size-matching-database.md)
- [Yao's principle, lower-bound form](../../../../../TheoryOfComputation/randomized-and-quantum-complexity/randomized-computation/yao-s-minimax-principle/exists-le-expected-cost.md)

## Remarks

The source's claims beyond the statement above. The source states the consequence informally as its Theorem 1.1 (§1, sheet 2 of the authors' copy): every one-round randomized MPC algorithm computing $q$ on $p$ servers needs space exponent $\varepsilon \ge 1 - 1/\tau^*(q)$, even on matching databases. The source also states that its lower bounds, proved with one input server per relation, carry over to the standard MPC model, in which the input starts evenly distributed among the $p$ servers, by simulating the algorithm on an initial block partition that assigns the first $p/\ell$ servers to $S_1$, the next $p/\ell$ servers to $S_2$, and so on (§2.4, sheet 5 of the authors' copy).

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §1, Theorem 1.1, p. 2, and §3.2, Corollary 3.5, pp. 6–7](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=6).
- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, [arXiv:1306.5972v1, §3, p. 10 and footnote 3, p. 12](https://arxiv.org/pdf/1306.5972v1#page=10) (explicit no-unary-relations assumption).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2, Lemma 4.2.4, p. 38](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=48) (explicit soundness condition $A(I) \subseteq q(I)$).
