# Kot-Lewis-van den Driessche integrodifference invasion speeds and fat-tailed acceleration

For integrodifference models of growth and dispersal, the invasion speed is a minimax formula in the dispersal kernel's moment generating function, and fat-tailed kernels make invasions accelerate.

Let $n_{t+1}(x) = \int_{\mathbb{R}}k(x - y)f(n_t(y))\,dy$, where $k$ is a continuous, everywhere positive, symmetric probability density and $f : [0, n^*] \to [0, n^*]$ is continuous and nondecreasing with $f(0) = 0$, $f(n^*) = n^*$, $f(n) > n$ on $(0, n^*)$ and $f(n) \le R_0n$ with $R_0 = f'(0) > 1$. Let $M(s) = \int k(x)e^{sx}\,dx \in (0, \infty]$. Initial data $n_0$ are bounded measurable with $0 \le n_0 \le n^*$, compact support and $\int n_0 > 0$; then $n_t$ is continuous and positive for $t \ge 1$.

**Theorem (Kot, Lewis and van den Driessche, 1996).** If $M(s) < \infty$ for some $s > 0$, solutions spread asymptotically at speed

$$
c^* = \min_{s > 0}\frac{1}{s}\ln\bigl(R_0M(s)\bigr),
$$

that is, $\sup_{|x| \le (c^* - \varepsilon)t}(n^* - n_t(x)) \to 0$ for every $0 < \varepsilon < c^*$ and $\sup_{|x| \ge (c^* + \varepsilon)t}n_t(x) \to 0$ for every $\varepsilon > 0$, as $t \to \infty$. If $M(s) = \infty$ for all $s > 0$ (fat-tailed kernels), no finite speed exists and the invasion accelerates. For Laplace and Gaussian kernels the formula gives explicit speeds.

## Depends on

None.

## Proof depends on

- [Fenchel–Young inequality for the Legendre transform](../../../../../Probability/large-deviations/legendre-transform/le-legendre-transform.md)
- [Cramér's theorem in R^d](../../../../../Probability/large-deviations/cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Integrodifference models combining growth and dispersal, and the admissible initial data.
2. Linearization and exponential travelling profiles giving c* via the moment generating function (linear determinacy under f(n) <= R_0 n).
3. Fat-tailed kernels, absence of a finite speed and accelerating invasions.

## Sources

- [M. Kot, M. A. Lewis and P. van den Driessche, *Dispersal data and the spread of invading organisms*, Ecology 77 (1996), 2027-2042](https://doi.org/10.2307/2265698)
