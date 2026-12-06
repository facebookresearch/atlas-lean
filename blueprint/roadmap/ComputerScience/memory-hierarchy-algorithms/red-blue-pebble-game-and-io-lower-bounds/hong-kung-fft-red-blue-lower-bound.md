# Hong–Kung FFT I/O lower bound in the red–blue pebble game

In the red–blue pebble game with $3 \le S \le n / 8$ red pebbles, the $n$-point FFT butterfly DAG needs $\Omega(n \log n / \log S)$ I/Os.

Let $G_{\mathrm{FFT}}(n)$ be the $n$-point radix-$2$ Fast Fourier Transform butterfly DAG with $n = 2^k$ ($k \ge 5$), which has $n(k + 1) = n(\log_2 n + 1)$ vertices arranged in $k + 1$ stages of $n$ vertices each (maximum in-degree $2$). Let $S$ be an integer fast-memory size satisfying $3 \le S \le n / 8$.

**Theorem (Hong–Kung, Corollary 4.1).** Every $2S$-dominator partition of $G_{\mathrm{FFT}}(n)$ requires at least

$$
P_D(2S) \ge \frac{n(\log_2 n + 1)}{4 S \log_2(2S)} = \Omega\!\left(\frac{n \log n}{S \log S}\right)
$$

subsets, and therefore for $3 \le S \le n / 8$ the minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md) satisfies

$$
Q\bigl(G_{\mathrm{FFT}}(n), S\bigr) \ge S\bigl(P_D(2S) - 1\bigr) = \Omega\!\left(\frac{n \log n}{\log S}\right).
$$

## Proof sketch

By the [dominator-set size bound](fft-dominator-set-size-bound.md), each subset of a $2S$-dominator partition has at most $4S\log_2(2S)$ of the $n(\log_2 n + 1)$ vertices, and the [$S$-partition theorem](hong-kung-s-partition-io-lower-bound.md) gives

$$
Q \ge \frac{n(\log_2 n + 1)}{4 \log_2(2S)} - S \ge \frac{n(\log_2 n + 1)}{8 \log_2(2S)} = \Omega\!\left(\frac{n \log n}{\log S}\right).
$$

## Depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)
- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)

## Proof depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)
- [Dominated vertex sets of the FFT butterfly DAG](fft-dominator-set-size-bound.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 4, Corollary 4.1.
