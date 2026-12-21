# Almost-sure limits of the site frequency spectrum at a fixed time and at a fixed size

**Model.** Let $(Z(t))_{t\ge0}$ be a continuous-time Galton–Watson process starting from one
individual. Each individual lives for an exponential time of rate $a>0$ and then has $k$ offspring
with probability $u_k$. Assume the offspring mean

$$
m=\sum_{k\ge0}ku_k>1
$$

and the finite-third-moment condition $\sum_{k\ge0}k^3u_k<\infty$. The population growth rate is
$\lambda=a(m-1)$. Under the neutral infinite-sites model, mutations occur independently on each
lineage at rate $\nu>0$.

For a realization $\omega$, let $Z(t)$ be the population size, $S_j(t)$ the number of mutation
sites carried by exactly $j$ individuals alive at time $t$, and $M(t)=\sum_{j\ge1}S_j(t)$ the total
number of mutation sites present. Let

$$
\tau_N=\inf\{t\ge0:Z(t)\ge N\},
\qquad
p_j(s)=\mathbb P(Z(s)=j\mid Z(0)=1),
$$

and let $Y$ be the martingale limit of $e^{-\lambda t}Z(t)$.

**Theorem.** For almost every surviving realization $\omega$, all of the following limits hold.

**1. Population growth.** As $t\to\infty$,
$e^{-\lambda t}Z(t)\to Y$.

**2. Fixed-time spectrum.** For every $j\ge1$,

$$
e^{-\lambda t}S_j(t)\longrightarrow \nu Yc_j,
\qquad
c_j=\int_0^\infty e^{-\lambda s}p_j(s)\,ds.
$$

**3. Fixed-size spectrum.** For every $j\ge1$,

$$
\frac{S_j(\tau_N)}{N}\longrightarrow\nu c_j
\qquad\text{as }N\to\infty.
$$

**4. Fixed-time burden.** Writing

$$
c_M=\int_0^\infty e^{-\lambda s}\bigl(1-p_0(s)\bigr)\,ds,
$$

one has $e^{-\lambda t}M(t)\to\nu Yc_M$ as $t\to\infty$.

**5. Fixed-size burden.** As $N\to\infty$,
$M(\tau_N)/N\to\nu c_M$.

## Remarks

The large-size hitting-time approximation is stated on [its own page](../../hitting-time-sub-log-tendsto.md).
The explicit birth–death limits are on the [birth–death page](../../birth-death-limits.md). The
singleton-fraction identities, range, monotonicity and the resulting estimators remain on the pages
[Singleton fraction](../../singleton-fraction-eq.md),
[Singleton-fraction range](../../singleton-fraction-mem-ioc.md),
[Strict monotonicity](../../strict-anti-on-singleton-fraction.md),
[Extinction estimate](../../tendsto-extinction-estimate.md), and
[Rate estimate](../../tendsto-rate-estimate.md).

## Sources

- Einar Bjarki Gunnarsson, Kevin Leder and Xuanming Zhang, "Limit theorems for the site frequency
  spectrum of neutral mutations in an exponentially growing population", *Stochastic Processes
  and their Applications* 182 (2025), 104565, <https://doi.org/10.1016/j.spa.2025.104565>;
  numbering as in arXiv:2307.03346: Section 2.3 (the limit $Y$), Theorem 1, Eqs. (5) and (7), and
  Proposition 2, Eqs. (9) and (10).
