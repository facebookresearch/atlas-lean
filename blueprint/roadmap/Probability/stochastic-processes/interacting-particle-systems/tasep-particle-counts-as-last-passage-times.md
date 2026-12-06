# Step-initial TASEP particle counts as exponential last-passage times

For Rost's totally asymmetric simple exclusion process started from the step configuration, the number of particles to the right of a site is controlled by an exponential last-passage time.

Let $u(i, j)$, $(i, j) \in \mathbb{Z}_+^2$, be i.i.d. exponential random variables with parameter $1$, and let $H(M, N)$ be the last-passage time over up-right paths from $(1, 1)$ to $(M, N)$. Let $(\eta_k(t))_{k \in \mathbb{Z}}$ be Rost's exclusion process, with initial configuration $\mathbf{1}_{(-\infty, 0]}(k)$, in which a particle jumps with exponential rate $1$ one step to the right provided the site $k + 1$ is empty, coupled to the weights so that $H(N, M)$ is the first time at which the particle starting at $-(N - 1)$ has moved exactly $M$ steps to the right. Let $Y(k, t) = \sum_{j > k} \eta_j(t)$ be the number of particles to the right of $k$ at time $t$. Then for all integers $m \ge 0$ and $k \ge -m$ and all $t \ge 0$,

$$
\mathbb{P}[Y(k, t) \le m] = 1 - \mathbb{P}[H(m + k + 1, m + 1) \le t].
$$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation](johansson-exponential-last-passage-tracy-widom.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation](johansson-exponential-last-passage-tracy-widom.md)

## Sources

- K. Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, arXiv:math/9903134, the paragraph before Corollary 1.7 (the definition of $Y(k, t)$ and the identity), with the process defined after (1.17), [Springer](https://doi.org/10.1007/s002200050027).
