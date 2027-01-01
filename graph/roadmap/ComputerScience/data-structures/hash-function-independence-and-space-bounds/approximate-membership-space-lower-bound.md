# Carter–Floyd–Gill–Markowsky–Wegman: space lower bound for approximate membership

Carter, Floyd, Gill, Markowsky and Wegman proved that any representation of an $n$-element set that answers membership queries with no false negatives and false-positive rate at most $\varepsilon$ needs at least about $n \log_2(1/\varepsilon)$ bits as the universe grows with $n$ and $\varepsilon$ fixed; the idealised size of an optimized Bloom filter for large $n$ is larger by a factor $\log_2 e$.

**Theorem (Carter–Floyd–Gill–Markowsky–Wegman, 1978).** Let $U$ be a universe of size $u$, let $1 \le n < u$ and $0 < \varepsilon < 1$. Suppose a data structure assigns to every $n$-element set $S \subseteq U$ a memory state $M(S)$ of $s$ bits, and a query procedure maps each state $M$ and each $x \in U$ to an answer such that every $x \in S$ is accepted and, for every $S$, at most $\varepsilon (u - n)$ elements of $U \setminus S$ are accepted. Then

$$
2^s \ge \binom{u}{n} \Big/ \binom{n + \lfloor \varepsilon (u - n) \rfloor}{n},
$$

and consequently, as $u \to \infty$ with $n$ and $\varepsilon$ fixed, $2^s \ge (1 - o(1)) \, \varepsilon^{-n}$, that is, $s \ge n \log_2(1/\varepsilon) - o(1)$.

## Expansion

Each memory state accepts a fixed set $A \subseteq U$ of size at most $n + \varepsilon(u - n)$, and can therefore represent only those $n$-sets contained in $A$, at most $\binom{n + \varepsilon(u-n)}{n}$ of them. Since every $n$-set must be represented by some state, the number of states $2^s$ is at least the ratio of binomial coefficients, and Stirling-type estimates of this ratio give $(1/\varepsilon)^n$ asymptotically. For comparison, a Bloom filter has a probabilistic false-positive guarantee over its random hashes, rather than a guarantee for every fixed state. Its idealised size, for large $n$ and with the number of hash functions optimized as a real number, is $n \log_2(1/\varepsilon) \log_2 e$ bits, a factor $\log_2 e$ above the bound. This is not a formula for fixed $n$, where the numbers of bits and of hash functions are integers and rounding matters.

Key unstated prerequisites needed before this node is ready for formalization:

- Approximate membership (Bloom-filter) semantics with one-sided error.
- Counting arguments over memory states and binomial coefficient estimates.
- The false-positive rate of Bloom filters as a function of space.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Carter, R. Floyd, J. Gill, G. Markowsky and M. Wegman, “Exact and approximate membership testers”, *Proceedings of the 10th Annual ACM Symposium on Theory of Computing (STOC 1978)* (1978), 59–65, [doi:10.1145/800133.804332](https://doi.org/10.1145/800133.804332) (lower bound theorem for approximate membership testers).
