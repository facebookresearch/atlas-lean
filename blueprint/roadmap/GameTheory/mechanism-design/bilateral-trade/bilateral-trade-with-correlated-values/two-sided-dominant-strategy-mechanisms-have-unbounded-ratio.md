# Two-sided dominant-strategy mechanisms have unbounded ratio

In [bilateral trade with joint values](bilateral-trade-with-jointly-distributed-values.md), for each $k$ let $\mathcal F_k$ be the discrete distribution with buyer values in $\{0, k, k^2, \dots, k^k\}$ and seller values in $\{0, 1, k, \dots, k^{k-1}\}$ defined in the source. Every dominant-strategy incentive compatible mechanism for $\mathcal F_k$ has approximation ratio $\Omega(k)$; in particular two-sided dominant-strategy mechanisms guarantee no constant fraction of the optimal welfare.

## Proof sketch

Every mechanism that is dominant-strategy incentive compatible for both players is a fixed-price mechanism with some price $p$. In $\mathcal F_k$ each instance $(b/k, b)$ with $b \in \{k, \dots, k^k\}$ has probability $1/b$ and contributes $1$ to welfare if it trades and $1/k$ otherwise, and at most two such $b$ satisfy $b \ge p \ge b/k$ (Lemma A.2); so a fixed price trades on at most two of these $k$ instances while the optimum trades on all of them, giving a ratio of at least $k/4$ for large $k$.

## Depends on

- [Bilateral trade with jointly distributed values](bilateral-trade-with-jointly-distributed-values.md)

## Proof depends on

None.

## Sources

- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 237–246, doi:10.1145/3618260.3649659, Appendix A, Theorem A.1 and Lemma A.2 (pp. 245–246).
