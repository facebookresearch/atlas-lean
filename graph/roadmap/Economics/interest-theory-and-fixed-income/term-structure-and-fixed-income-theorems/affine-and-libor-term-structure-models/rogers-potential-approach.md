# Rogers potential approach to positive interest rates

Bond prices built from a state-price density imply nonnegative interest rates exactly when that density is a positive supermartingale, and resolvents of Markov processes give a simple way to generate such densities with explicit short rates.

**Setting.** Let $\zeta$ be a strictly positive adapted state-price density with $\mathbb{E}[\zeta_T]<\infty$ for all $T$, and bond prices $P(t,T)=\mathbb{E}[\zeta_T\mid\mathcal{F}_t]/\zeta_t$ for $0\le t\le T$.

**Theorem (Rogers 1997).** The following hold.

- $P(t,T)\le1$ for all $t\le T$, equivalently $T\mapsto P(t,T)$ is nonincreasing, if and only if $\zeta$ is a supermartingale.
- $\zeta$ is a potential, meaning in addition $\mathbb{E}[\zeta_T]\to0$, if and only if $P(0,T)\to0$ as $T\to\infty$.
- Let $X$ be a Markov process with generator $\mathcal{G}$, $\alpha>0$, $g\ge0$ with $0<R_\alpha g<\infty$, where $R_\alpha g(x)=\mathbb{E}_x\int_0^\infty e^{-\alpha t}g(X_t)\,\mathrm{d}t$. Then $\zeta_t=e^{-\alpha t}R_\alpha g(X_t)$ is a positive supermartingale and the short rate is

$$
r_t=\frac{g(X_t)}{R_\alpha g(X_t)}\ge0 .
$$

**Proof idea.** $P(t,T)\le1$ is $\mathbb{E}[\zeta_T\mid\mathcal{F}_t]\le\zeta_t$. For the resolvent, $(\alpha-\mathcal{G})R_\alpha g=g$ makes the drift of $\zeta$ equal to $-e^{-\alpha t}g(X_t)=-r_t\zeta_t$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [L. C. G. Rogers, The potential approach to the term structure of interest rates and foreign exchange rates, Mathematical Finance 7 (1997), 157-176](https://doi.org/10.1111/1467-9965.00029)
