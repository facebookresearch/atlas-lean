# Absolute summability from bounds at prime powers

Let $F$ be a multiplicative complex
arithmetic function. Suppose $b,d$ are nonnegative summable sequences and
$|F(p^{k+1})| \le b(p)d(k)$ for every prime $p$ and every $k \ge 0$. Then $\sum_n |F(n)|$ is
finite.

## Sources

- standard argument from unique factorization. Distinct $n \ge 1$ give distinct finite sets of pairs $(p, \nu_p(n))$, where $p$ runs over the primes dividing $n$ and $\nu_p(n) \ge 1$ is the exponent of $p$ in $n$, and multiplicativity bounds $|F(n)|$ by the product of $b(p)\,d(\nu_p(n) - 1)$ over these pairs. Hence $\sum_{n \ge 1} |F(n)|$ is at most the sum, over all finite sets of pairs $(p, k)$ with $p$ prime and $k \ge 1$, of the product of $b(p)\,d(k - 1)$ over the set, and this sum is at most $\exp\left(\sum_p b(p) \sum_k d(k)\right)$.
