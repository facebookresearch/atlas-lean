# Hong–Kung FFT I/O lower bound in the red–blue pebble game

In the red–blue pebble game with $S$ red pebbles, the $n$-point FFT butterfly DAG needs $\Omega(n \log n / \log S)$ I/Os.

Let $G_{\mathrm{FFT}}(n)$ be the $n$-point radix-$2$ Fast Fourier Transform butterfly DAG with $n = 2^k$, which has $n(k + 1) = n(\log_2 n + 1)$ vertices arranged in $k + 1$ stages of $n$ vertices each (maximum in-degree $2$). Let $S \ge 2$ be the number of red pebbles.

**Theorem (Hong–Kung, Theorem 4.1 and Corollary 4.1).** For $S \ge 2$, every $S$-dominator partition of $G_{\mathrm{FFT}}(n)$ has $P_D(S) = \Omega\bigl(n \log n / (S \log S)\bigr)$ subsets, and the minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md) satisfies

$$
Q\bigl(G_{\mathrm{FFT}}(n), S\bigr) \cdot \log S = \Omega(n \log n).
$$

## Remarks

Derived here, and not stated by Hong and Kung: with the [dominator-set bound](fft-dominator-set-size-bound.md) $|U| \le 2 d \log_2 d$, every $2S$-dominator partition has $P_D(2S) \ge n(\log_2 n + 1)/(4 S \log_2(2S))$, and for $k \ge 5$ and $3 \le S \le n/8$ this gives $Q \ge n(\log_2 n + 1)/(8 \log_2(2S))$.

## Proof sketch

By the [dominator-set bound](fft-dominator-set-size-bound.md) from the proof of Theorem 4.1, each subset of a $2S$-dominator partition has $O(S \log S)$ of the $n(\log_2 n + 1)$ vertices, and the [$S$-partition theorem](hong-kung-s-partition-io-lower-bound.md) gives $Q \ge S(P_D(2S) - 1)$.

## Depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)
- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)

## Proof depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)
- [Dominated vertex sets of the FFT butterfly DAG](fft-dominator-set-size-bound.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 4, Theorem 4.1 and Corollary 4.1.
