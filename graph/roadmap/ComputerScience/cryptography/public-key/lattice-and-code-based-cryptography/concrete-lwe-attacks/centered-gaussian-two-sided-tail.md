# Two-sided tail bound for a centered real Gaussian

Let $R$ be a centered real Gaussian random variable with standard deviation $\sigma>0$. At $k>0$ standard deviations, the two-sided tail satisfies

$$
\Pr[|R|>k\sigma]\le 2\exp(-k^2/2).
$$

This probability concerns the real variable itself, before rounding or reduction modulo a prime.

## Depends on

None.

## Proof depends on

- [Standardization of a Gaussian cumulative distribution function](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)
- [Reflection identity for the standard Gaussian cumulative distribution function](../../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-neg.md)
- [Standard-normal upper-tail bound](../../../../../Probability/distributions/continuous/gaussian-real-ioi-le-half-exp.md)

## Sources

- R. Vershynin, *High-Dimensional Probability*, 2nd ed., Cambridge University Press, 2026, [author's text](https://webapps.math.uci.edu/~rvershyn/papers/HDP-book/HDP-2.pdf), proof of Proposition 2.6.1, (iv) ⇒ (i), for the two-sided exponential-moment bound.
- A. Mahajan, [*Stochastic Control and Decision Theory*, §45](https://adityam.github.io/stochastic-control/probability/sub-gaussian.html), Gaussian moment-generating function preceding Proposition 45.2 and the two tail bounds of Lemma 45.1 (version read December 12, 2026).
