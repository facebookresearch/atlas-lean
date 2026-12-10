# Weighted sums of super-Fréchet losses dominate a generalized mean

Let $X_1, \dots, X_n$ be [super-Fréchet](super-frechet-distribution.md) random variables with distribution functions $F_1, \dots, F_n$, negatively lower orthant dependent in the sense of [this page](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md), let $\theta_1, \dots, \theta_n \in (0, 1)$ with $\sum_i \theta_i = 1$, and let $r \ge 0$. Let $X$ have the distribution function $M_r(F_1, \dots, F_n)$, where $M_r(u_1, \dots, u_n)$ $= (\theta_1 u_1^r + \dots + \theta_n u_n^r)^{1/r}$ for $r > 0$ and $M_0(u_1, \dots, u_n) = u_1^{\theta_1} \cdots u_n^{\theta_n}$. Then

$$\Pr\{X \le x\} \ge \Pr\{\theta_1 X_1 + \dots + \theta_n X_n \le x\} \qquad\text{for all } x \in \mathbb R.$$

## Depends on

- [Super-Fréchet distribution](super-frechet-distribution.md): the hypothesis on the $X_i$.
- [Weighted sums of extremely heavy-tailed losses dominate a single loss](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md): negative lower orthant dependence.

## Proof depends on

- [Distribution functions of super-Fréchet laws](characterization-of-super-frechet-laws.md): each $g_i = g_{F_i}$ is strictly increasing and concave on $(0, \infty)$ with $g_i(0+) = 0$, so $g_i(x) \ge \theta g_i(x/\theta)$ for $\theta \in (0, 1)$, that is $F_i(x/\theta) \le F_i(x)^\theta$. By negative lower orthant dependence, for $x > 0$, $\Pr\{\sum_i \theta_i X_i \le x\}$ $\le \Pr\{\theta_i X_i \le x \text{ for all } i\}$ $\le \prod_i F_i(x/\theta_i)$ $\le \prod_i F_i(x)^{\theta_i} = M_0(F_1(x), \dots, F_n(x))$.
- [The weighted geometric mean is at most the weighted power mean](weighted-geometric-mean-is-at-most-the-weighted-power-mean.md): $M_0 \le M_r$ for $r > 0$, which gives the claim; for $r = 0$ it is the previous bound, and for $x \le 0$ both sides are $0$.

## Sources

- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin*, 2026, <https://doi.org/10.1017/asb.2025.10053>, Section 4, Theorem 2 and its proof (step (3) cited there to Hardy, Littlewood and Pólya, Theorem 16).
