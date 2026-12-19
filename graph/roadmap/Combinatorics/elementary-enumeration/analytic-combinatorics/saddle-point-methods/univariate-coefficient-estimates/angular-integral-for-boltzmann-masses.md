# Angular integral for the masses of the coefficient tilt

Let $G(z)=\sum_{k\ge0}g_kz^k$ be a nonzero series with nonnegative real coefficients and radius of convergence $\rho>0$, let $0<r<\rho$, and let $X_r$ have the coefficient tilt $\mu_{G,\log r}$. Then for every integer $k\ge0$

$$\mathbb P(X_r=k)=\frac{g_kr^k}{G(r)}=\frac{1}{2\pi G(r)}\int_{-\pi}^{\pi}G(re^{i\theta})\,e^{-ik\theta}\,d\theta.$$

## Depends on

- [Tilted coefficient measure](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-tilted-measure.md)

## Proof depends on

- [Interior-radius masses and PGF of the coefficient tilt](boltzmann-size-law.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, the Cauchy coefficient formula in polar coordinates (51), p. 565; Note VIII.9, first display, p. 567; the Boltzmann probabilities $g_nr^n/G(r)$, p. 566](https://ac.cs.princeton.edu/home/AC.pdf).
