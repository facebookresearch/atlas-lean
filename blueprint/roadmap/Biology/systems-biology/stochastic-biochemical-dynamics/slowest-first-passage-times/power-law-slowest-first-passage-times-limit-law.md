# Power-law slowest first passage times: limit law

This page concerns the slowest of many independent first passage times when the survival probability of one searcher decays like a power law. It answers how the $(k+1)$-st slowest time, rescaled by $N^{1/p}$, is distributed when the number $N$ of searchers grows, together with the slower times.

Let $\tau > 0$ be a first passage time and let $\tau_1, \dots, \tau_N$ be $N$ independent copies of $\tau$, with order statistics $T_{1,N} \le \dots \le T_{N,N}$. So $T_{N-k,N}$ is the $(k+1)$-st slowest of the $N$ copies, and $T_{N,N} = \max\{\tau_1, \dots, \tau_N\}$. Suppose its survival probability decays like a power law: $\mathbb P(\tau > t) \sim (\lambda t)^{-p}$ as $t \to \infty$, for some $\lambda > 0$ and $p > 0$. Here $f(t) \sim g(t)$ means $f(t)/g(t) \to 1$.

The upper incomplete gamma function is $\Gamma(a, x) = \int_x^\infty u^{a-1} e^{-u}\,du$. For each integer $k \ge 0$, $Z_k$ is a random variable with $\mathbb P(Z_k \le z) = \Gamma(k+1, z^{-p})/k!$ for $z > 0$ and $\mathbb P(Z_k \le z) = 0$ for $z \le 0$. In particular, $Z_0$ is this random variable for $k = 0$, the limit for the slowest time $T_{N,N}$. The variables $E_1, E_2, \dots$ are independent exponential random variables with rate $1$ (unit-rate exponentials). The arrow $\xrightarrow{d}$ is convergence in distribution as $N \to \infty$, and $\overset{d}{=}$ is equality in distribution. A random vector converges jointly when it converges in distribution as a vector as $N \to \infty$. The Fréchet law with shape $p$ is the law on $(0, \infty)$ with distribution function $z \mapsto \exp(-z^{-p})$.

**Theorem.** For each fixed integer $k \ge 0$,
$$\frac{\lambda T_{N-k,N}}{N^{1/p}} \xrightarrow{d} Z_k, \qquad \mathbb P(Z_k \le z) = \frac{\Gamma(k+1, z^{-p})}{k!} \ (z > 0), \quad \mathbb P(Z_k \le z) = 0 \ (z \le 0),$$
with $Z_k \overset{d}{=} (E_1 + \dots + E_{k+1})^{-1/p}$ for independent unit-rate exponentials $E_i$. For $k = 0$ the limit is Fréchet with shape $p$, $\mathbb P(Z_0 \le z) = \exp(-z^{-p})$. The vector $N^{-1/p}\lambda\,(T_{N-k,N}, \dots, T_{N,N})$ converges jointly to $\bigl((E_1 + \dots + E_{k+1})^{-1/p}, \dots, E_1^{-1/p}\bigr)$.

## Depends on

None.

## Proof depends on

- [Poisson limit of elementary symmetric sums of uniformly small terms](../../../bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/tendsto-elem-symm.md)

## Expansion

At $t = N^{1/p} z/\lambda$ the expected number of unfinished searchers is $N\,\mathbb P(\tau > t) \to z^{-p}$, so the Poisson limit of the binomial count gives the theorem exactly as in the exponential case.

## Sources

- S. D. Lawley and J. Johnson, *Slowest first passage times, redundancy, and menopause timing*, J. Math. Biol. (2023), <https://doi.org/10.1007/s00285-023-01921-9>; arXiv:2206.09255. Numbering as in arXiv v2: Section 2.3, Theorem 5 (journal version: Theorem 4).
