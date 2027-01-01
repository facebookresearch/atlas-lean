# Dybvig-Ingersoll-Ross: long rates can never fall

In an arbitrage-free market, the limiting long zero-coupon yield and the limiting long forward rate, whenever they exist, are almost surely nondecreasing in time; a fall would allow arbitrage with very long bonds.

**Setting.** Let bond prices $P(t,T)$ be given by an equivalent martingale measure, as in the zero-coupon bond page. Define the long zero-coupon rate and long forward rate

$$
\ell_t=\lim_{T\to\infty}\frac{-\ln P(t,T)}{T-t},\qquad f_t(\infty)=\lim_{T\to\infty}f(t,T),
$$

when the limits exist almost surely in $[-\infty,\infty]$.

**Theorem (Dybvig, Ingersoll and Ross 1996).** For $0\le s<t$, if $\ell_s$ and $\ell_t$ exist then $\ell_s\le\ell_t$ almost surely; likewise $f_s(\infty)\le f_t(\infty)$ almost surely whenever both long forward rates exist.

## Expansion

- Write $P(s,T)=\mathbb{E}_{\mathbb{Q}}\big[e^{-\int_s^tr_u\mathrm{d}u}P(t,T)\mid\mathcal{F}_s\big]$.
- Raise to the power $1/(T-s)$ and let $T\to\infty$; the discount factor over $[s,t]$ contributes nothing in the limit.
- A sublinearity argument on the conditional expectation, made rigorous by Hubalek, Klein and Teichmann, shows that the negative logarithm of the root limit is at most the conditional essential infimum of $\ell_t$ given $\mathcal{F}_s$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [P. H. Dybvig, J. E. Ingersoll Jr. and S. A. Ross, Long forward and zero-coupon rates can never fall, Journal of Business 69 (1996), 1-25](https://doi.org/10.1086/209677)
- F. Hubalek, I. Klein and J. Teichmann, A general proof of the Dybvig-Ingersoll-Ross theorem: long forward rates can never fall, Mathematical Finance 12 (2002), 447-451 (rigorous general proof).
