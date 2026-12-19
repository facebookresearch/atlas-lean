# The first entry as an Eulerian transform

Let $0<q\le1$ be real. Let $p_{n,i}$ denote the normalized first-letter polynomials at this shift and let $\mathcal A$ be the real-linear map sending $t^k$ to the Eulerian polynomial that counts weak excedances. For every integer $n\ge1$,

$$
p_{n+1,1}(t)=\mathcal A((t+q)^n)=\sum_{\sigma\in S_n} t^{\operatorname{exc}(\sigma)}(t+q)^{|F(\sigma)|}.
$$

Here $S_n$ permutes $\{1,\ldots,n\}$, $\operatorname{exc}(\sigma)$ counts indices with $\sigma(i)>i$, and $F(\sigma)$ is the set of fixed points.

## Depends on

- [The Eulerian transformation with weak excedances](weak-excedance-eulerian-transform.md)
- [Normalized first-letter polynomials for a fixed shift](normalized-first-letter-recurrence.md)
- [Number of excedances](../../../../Combinatorics/stirling-bell-eulerian/eulerian-numbers/associated-stirling-eulerian-numbers/excedance-count.md)

## Proof depends on

- [Linear map](../../../modules/linear-map.md)
- The binomial expansion and grouping terms of a finite sum by a statistic.
- [Number of descents of a permutation](../../../../Combinatorics/permutations/permutation-patterns/king-permutations/perm-descent-count.md) with positions numbered from one.
- The weighted descent identity attributed to Steingrímsson on p. 8, and the first-letter insertion recurrences there.

## Expansion

Separate the fixed-point expansion from the change to descent weights. In the latter sum track the positions that are both preceded by a smaller letter and smaller than every later letter, with an initial sentinel below all letters. Group by first letter, remove one factor $t+q$ in the first group and verify the two insertion rules, including the first and last possible new letters. Recover the unnormalized sum from the next row.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), Proposition 3.1, (4), p. 4, its specialization at the start of §4, p. 7, and the proof of Theorem 4.4, pp. 8 and 10. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
- Mathlib: [add_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Sum.lean#L76 "add_pow") for expansion before applying the linear map.
