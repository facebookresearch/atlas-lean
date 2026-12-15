# Flajolet–Martin trailing-zeros bitmap sketch for distinct elements

The Flajolet–Martin probabilistic counting bitmap records which trailing-zero levels occur among hashed stream items and uses the lowest unset bit (averaged over $k$ bitmaps) to estimate the distinct count $F_0$ independently of item multiplicities.

## Definition

Let $n \ge 2$, let $k \ge 1$ be the number of bitmaps, and let $L$ be an integer with $L > \log_2(n/k) + 4$ (Flajolet and Martin, Section 4, (41)). For a nonzero $L$-bit integer $y \in \{1, \dots, 2^L - 1\}$, let $\rho(y) = \max\{j \ge 0 : 2^j \mid y\}$ denote the number of trailing zero bits of $y$ (with $\rho(0) = L$). Given a hash function $h : \{1, \dots, n\} \to \{0, 1\}^L$, the *Flajolet–Martin bitmap sketch* processes a stream $x_1, \dots, x_m \in \{1, \dots, n\}$ by maintaining an $L$-bit vector $B[0 \dots L - 1]$ initialized to $0^L$ and setting $B[\rho(h(x_t))] \leftarrow 1$ for each arrival $x_t$ (leaving $B$ unchanged if $\rho(h(x_t)) = L$).

Because the bitwise OR operation is idempotent and commutative, $B$ depends only on the set of distinct elements in the stream. Letting $R = \min\{j \ge 0 : B[j] = 0\}$ be the index of the least zero bit of $B$ (and $R = L$ if every bit is set), the *Flajolet–Martin estimator* is $2^R / \varphi$ with bias constant $\varphi \approx 0.77351$, and *stochastic averaging* partitions items across $k$ independent bitmaps $B_1, \dots, B_k$ via $h_0(x) \in [k]$ to output $(k / \varphi) \cdot 2^{\bar{R}}$, where $\bar{R} = \frac{1}{k}\sum_{j=1}^k R_j$ is the mean of the indices $R_1, \dots, R_k$ of the $k$ bitmaps. Here $F_0 = |\{i \in [n] : f_i > 0\}|$ is the number of values with positive frequency $f_i$.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency of an element in a stream](../../frequency-moments-of-data-streams/freq.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency of an element in a stream](../../frequency-moments-of-data-streams/freq.md)

## Background

- [Constant-factor estimation of the number of distinct elements](../../streaming-and-memory-hierarchy-models/part-01/constant-factor-estimation-of-the-number-of.md): Single-register maximum trailing-zero estimator for constant-factor $F_0$ approximation.

## Sources

- P. Flajolet and G. N. Martin, "Probabilistic counting algorithms for data base applications", *Journal of Computer and System Sciences* 31(2):182–209, 1985, Sections 2, 3 and 4, [https://doi.org/10.1016/0022-0000(85)90041-8](https://doi.org/10.1016/0022-0000(85)90041-8).
