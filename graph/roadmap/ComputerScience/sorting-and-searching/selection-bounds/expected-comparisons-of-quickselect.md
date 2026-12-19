# Expected comparisons of quickselect

Quickselect finds the element of rank $k$ among $n$ distinct keys: it chooses a pivot uniformly at random, compares it with each of the other $n - 1$ keys, and then returns the pivot if it has rank $k$ and otherwise recurses into the side that contains rank $k$. Let $T_{n,k}$ be its number of comparisons. For every $n \ge 1$ and every rank $1 \le k \le n$, its expected number of comparisons satisfies $\mathbb{E}[T_{n,k}] < 4n$. If $n \to \infty$ and $k \sim xn$ for a fixed $0 < x < 1$, then

$$\frac{\mathbb{E}[T_{n,k}]}{n} \to 2 - 2x \ln x - 2(1 - x)\ln(1 - x);$$

in particular, for the median ($x = 1/2$) the expected number of comparisons is $(2 + 2\ln 2)n + o(n)$.

## Depends on

- [Expected running time](../../randomized-algorithms/average-case-running-time/expected-time.md)

## Sources

- A. Blum, "Lecture 4: Selection (deterministic & randomized): finding the median in linear time", 15-451 Algorithms lecture notes, Carnegie Mellon University, Fall 2011, §4.2, Theorem 4.1 and its proof: with $n - 1$ comparisons per partition, $T(n) = \max_k T(n, k) < 4n$, <https://www.cs.cmu.edu/~avrim/451f11/lectures/lect0908.pdf>
- L. Devroye, "On the probabilistic worst-case time of “Find”", *Algorithmica* 31 (2001), 291–303, Introduction (p. 291): for the pivot compared with the $n - 1$ remaining elements, "if k ∼ xn as n → ∞ and x ∈ (0, 1) is fixed, then E{Tn,k}/n → 2 − 2t log t − 2(1 − t) log(1 − t) (Grübel and Rösler, 1996)", with $t = x$, <https://doi.org/10.1007/s00453-001-0046-2>
