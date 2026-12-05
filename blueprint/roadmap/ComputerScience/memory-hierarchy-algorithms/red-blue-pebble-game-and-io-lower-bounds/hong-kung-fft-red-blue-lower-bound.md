# Hong–Kung FFT I/O lower bound in the red–blue pebble game

In the red–blue pebble game with $3 \le S \le n / 8$ red pebbles, every vertex subset of the $n$-point FFT butterfly DAG dominated by at most $d \ge 2$ vertices contains at most $2 d \log_2 d$ vertices, forcing $\Omega(n \log n / \log S)$ I/Os.

Let $G_{\mathrm{FFT}}(n)$ be the $n$-point radix-$2$ Fast Fourier Transform butterfly DAG with $n = 2^k$ ($k \ge 5$), which has $n(k + 1) = n(\log_2 n + 1)$ vertices arranged in $k + 1$ stages of $n$ vertices each (maximum in-degree $2$). Let $S$ be an integer fast-memory size satisfying $3 \le S \le n / 8$.

**Theorem (Hong–Kung Theorem 4.1 and Corollary 4.1).**

**1. Dominator-set size bound.** Any subset $U \subseteq V(G_{\mathrm{FFT}}(n))$ possessing a dominator set of size at most $d$ (with $2 \le d < n$) satisfies

$$
|U| \le 2 d \log_2 d.
$$

**2. Partition and I/O lower bound.** Every $2S$-dominator partition of $G_{\mathrm{FFT}}(n)$ requires at least

$$
P_D(2S) \ge \frac{n(\log_2 n + 1)}{4 S \log_2(2S)} = \Omega\!\left(\frac{n \log n}{S \log S}\right)
$$

subsets, and therefore for $3 \le S \le n / 8$ the minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md) satisfies

$$
Q\bigl(G_{\mathrm{FFT}}(n), S\bigr) \ge S\bigl(P_D(2S) - 1\bigr) = \Omega\!\left(\frac{n \log n}{\log S}\right).
$$

## Proof sketch

Hong and Kung prove $|U| \le 2 d \log_2 d$ ($d \ge 2$) by induction on $k = \log_2 n$, splitting $G_{\mathrm{FFT}}(n)$ into two $(n/2)$-point FFT subgraphs $A$ and $B$ feeding the final output stage partitioned into halves $C$ and $D$. Letting $d_A, d_B, d_C, d_D$ be the dominator counts in $A, B, C, D$ (with $d_A + d_B + d_C + d_D \le d$), the inductive hypothesis bounds $|U \cap A| \le 2 d_A \log_2 d_A$ and $|U \cap B| \le 2 d_B \log_2 d_B$ (with the base cases $d_A \le 1$ or $d_B \le 1$ handled directly since a single dominator dominates at most $1$ vertex), while every output vertex in $U \cap (C \cup D)$ outside the dominator set requires a dominated parent in both $A$ and $B$, contributing at most $d_C + d_D + 2\min(d_A, d_B)$ vertices. Using $2 x \log_2 x + 2 y \log_2 y + 2\min(x, y) \le 2(x + y)\log_2(x + y)$ for $x, y \ge 0$ (with $0 \log_2 0 = 0$) completes the induction. Dividing $n(\log_2 n + 1)$ by $4 S \log_2(2S)$ gives $P_D(2S) \ge \frac{n(\log_2 n + 1)}{4 S \log_2(2S)}$; for $3 \le S \le n / 8$, the leading term $\frac{n(\log_2 n + 1)}{4 \log_2(2S)}$ is at least $n / 4 \ge 2S$, so subtracting $S$ in [Hong–Kung's $S$-partition theorem](hong-kung-s-partition-io-lower-bound.md) leaves

$$
Q \ge \frac{n(\log_2 n + 1)}{4 \log_2(2S)} - S \ge \frac{n(\log_2 n + 1)}{8 \log_2(2S)} = \Omega\!\left(\frac{n \log n}{\log S}\right).
$$

## Depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)

## Proof depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 4, Theorem 4.1 and Corollary 4.1.
