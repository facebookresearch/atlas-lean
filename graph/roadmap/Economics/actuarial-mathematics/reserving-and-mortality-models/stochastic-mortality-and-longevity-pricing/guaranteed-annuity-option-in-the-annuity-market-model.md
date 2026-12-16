# Guaranteed annuity option in the annuity market model

Work in the setting of the [longevity bond price](longevity-bond-price-under-independent-interest-and-mortality.md) page: $S(u, x)$ is the survivor index of the cohort aged $x$ at time $0$, $\mathcal H_t$ is the combined filtration of the interest-rate and mortality term structures, and $B(t, T, x)$ is the time-$t$ price of the $(T, x)$-longevity bond, which pays $S(T, x)$ at time $T$. Fix an integer $T$ and suppose that

$$X(t) = \sum_{s = T + 1}^{\infty} B(t, s, x)$$

is finite and positive for $t \le T$; the forward annuity rate is $F(t, T, x) = B(t, T, x)/X(t)$. Let $P^X$ be a probability measure equivalent to the real-world measure under which $V(t)/X(t)$ is a martingale for every tradeable price process $V$, and suppose that

$$dF(t, T, x) = F(t, T, x)\bigl(g_P(t, T, x)^\top dZ^{(X)}(t) + g_B(t, T, x)^\top dW^{(X)}(t)\bigr),$$

where $Z^{(X)}$ and $W^{(X)}$ are independent standard Brownian motions under $P^X$, of dimensions $n_Z$ and $n_W$, and $g_P$ and $g_B$ are deterministic. Let $K > 0$. A guaranteed annuity option pays each survivor at time $T$ the amount

$$G(T) = \frac{\max\{K - F(T, T, x), 0\}}{F(T, T, x)}.$$

Suppose that non-systematic mortality risk carries no risk premium: given the mortality information up to $T$, the number of survivors at $T$ of $N(t)$ policyholders alive at $t$ is binomial with parameters $N(t)$ and $S(T, x)/S(t, x)$. Then the value at time $t \le T$ of the option, per policyholder alive at $t$, is

$$G(t) = \frac{X(t)}{S(t, x)}\, E_{P^X}\bigl[\max\{K - F(T, T, x), 0\} \bigm| \mathcal H_t\bigr] = \frac{X(t)}{S(t, x)}\bigl(K\, \Phi(-d_2) - F(t, T, x)\, \Phi(-d_1)\bigr),$$

where $\Phi$ is the standard normal distribution function and

$$\sigma(t, T, x)^2 = \int_t^T \bigl(|g_P(u, T, x)|^2 + |g_B(u, T, x)|^2\bigr)\, du, \qquad d_1 = \frac{\log\bigl(F(t, T, x)/K\bigr) + \frac12 \sigma(t, T, x)^2}{\sigma(t, T, x)}, \qquad d_2 = d_1 - \sigma(t, T, x).$$

## Depends on

- [Longevity bond price under independent interest and mortality](longevity-bond-price-under-independent-interest-and-mortality.md): the survivor index, the filtration $\mathcal H_t$ and the bond prices $B(t, T, x)$.

## Proof depends on

No proof is written here yet.

## Sources

- A. J. G. Cairns, D. Blake and K. Dowd, "Pricing death: frameworks for the valuation and securitization of mortality risk", *ASTIN Bulletin* 36(1):79–120, 2006, <https://doi.org/10.2143/AST.36.1.2014145>, Section 4.2: the forward annuity rate $F(t, T, x)$ and $X(t)$, the measure $P^X$, equation (4.1) and the lognormal law that follows it, the option payoff $G(T)$, Remark 2.1.2 (no premium for non-systematic mortality risk), equations (4.2) and (4.3), and the closed form for $G(t)$ that follows (4.3).
