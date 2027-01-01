# Long-term factorization of the SDF via Perron-Frobenius

A Markov stochastic discount factor with a stochastically stable principal eigenfunction factors into an exponential at the long-run yield, a ratio of eigenfunction values, and a positive martingale; the eigenvalue governs yields of payoffs at long horizons.

**Setting.** Let $X$ be a Markov process on a state space $E$ and $M$ a strictly positive multiplicative functional with $M_0=1$ and $M_{t+s}=M_t\,(M_s\circ\theta_t)$, the [stochastic discount factor](stochastic-discount-factor.md) from $0$ to $t$. The pricing operators are $\mathbb{P}_tf(x)=E[M_tf(X_t)\mid X_0=x]$. Suppose $e:E\to(0,\infty)$ and $\rho\in\mathbb{R}$ satisfy $\mathbb{P}_te=e^{-\rho t}e$ for all $t\ge0$, and set $\hat M_t=e^{\rho t}M_t\,e(X_t)/e(X_0)$, a positive martingale with mean one defining $\hat P$ by $d\hat P=\hat M_t\,dP$ on $\mathcal{F}_t$. Assume stochastic stability: under $\hat P$, $X$ has a probability measure $\hat\varsigma$ with $\hat E[g(X_t)\mid X_0=x]\to\int g\,d\hat\varsigma$ for every bounded measurable $g$ and every $x$.

**Theorem (Hansen and Scheinkman 2009).** The discount factor factors as

$$
M_t=e^{-\rho t}\,\frac{e(X_0)}{e(X_t)}\,\hat M_t,
$$

$e$ is the only positive eigenfunction, up to scale, for which stochastic stability holds, and for every measurable $f$ with $f/e$ bounded,

$$
\lim_{t\to\infty}e^{\rho t}\,\mathbb{P}_tf(x)=e(x)\int\frac{f}{e}\,d\hat\varsigma.
$$

In particular, if $\int(f/e)\,d\hat\varsigma>0$, then $-\frac1t\log\mathbb{P}_tf(x)\to\rho$, the long-run yield.

## Expansion

- The martingale property of $\hat M$ follows from the eigenfunction equation and the Markov property; the factorization is then an identity.
- Rewrite $e^{\rho t}\mathbb{P}_tf(x)=e(x)\,\hat E[(f/e)(X_t)\mid X_0=x]$ and apply stochastic stability to obtain the limit and the long-run yield.
- Uniqueness: let $(e,\rho)$ and $(e',\rho')$ both have stochastically stable changes of measure, and apply the limit under each of them to $f=\min(e,e')$, for which $f/e$ and $f/e'$ are bounded and positive. Then $e^{\rho t}\mathbb{P}_tf(x)$ and $e^{\rho't}\mathbb{P}_tf(x)$ both have positive finite limits, which forces $\rho=\rho'$, and comparing the two limits at every $x$ shows that $e'$ is a constant multiple of $e$.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Proof depends on

- [Stochastic discount factor](stochastic-discount-factor.md)

## Sources

- [Hansen and Scheinkman, Long term risk: an operator approach](https://doi.org/10.3386/w12650)
