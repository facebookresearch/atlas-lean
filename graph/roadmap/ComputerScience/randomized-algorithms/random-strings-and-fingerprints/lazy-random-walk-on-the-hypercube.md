# Mixing of the lazy random walk on the hypercube

Let $n \ge 1$ and let $P$ be the transition matrix of the lazy random walk on $\{0,1\}^n$, which picks a coordinate $i$ and a fair bit $b$ uniformly and independently and overwrites coordinate $i$ with $b$. For every tolerance $\varepsilon > 0$, the least integer time $t \ge 0$ at which **every** starting vertex $x$ is within $\varepsilon$ of uniform, that is, at which the total variation distance $\frac{1}{2} \sum_{y} |P^t(x, y) - 2^{-n}|$ is at most $\varepsilon$, exists and is at most $\lceil n \log n + n \log(1/\varepsilon) \rceil_+$, with $\log$ the natural logarithm. This is a natural ceiling: it is zero if the real-valued expression is negative.

## Sources

- D. A. Levin and Y. Peres, "Markov Chains and Mixing Times", second edition, American Mathematical Society, 2017.
