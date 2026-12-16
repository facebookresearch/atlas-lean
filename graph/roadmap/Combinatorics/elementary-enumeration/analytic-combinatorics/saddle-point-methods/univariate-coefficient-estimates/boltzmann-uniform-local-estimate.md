# Uniform Gaussian estimate for Boltzmann size masses

Let $G$ have nonnegative Taylor coefficients and radius of convergence $0<\rho\le+\infty$. Assume Hayman admissibility at $\rho$, using finite-radius admissibility for $\rho<+\infty$ and entire admissibility otherwise. For $0<r<\rho$, let $X_r$ have the coefficient tilt $\mu_{G,\log r}$, and write $a,b$ for the Hayman auxiliary functions. As $r\uparrow\rho$,

$$\mathbb P(X_r=k)=\frac{1}{\sqrt{2\pi b(r)}}\left(e^{-(k-a(r))^2/(2b(r))}+\varepsilon_r(k)\right),\qquad\sup_{k\ge0}|\varepsilon_r(k)|\longrightarrow0,$$

where $k$ ranges over the nonnegative integers.

## Related statements

- [Hayman coefficient asymptotic at finite radius](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/hayman-coefficient-asymptotic.md)

## Depends on

- [Hayman-admissible function (finite radius)](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/is-hayman-admissible.md)
- [Hayman admissibility for entire functions](entire-hayman-admissibility.md)
- [Tilted coefficient measure](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/wiman-valiron-theory/wiman-tilted-measure.md)
- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Hayman auxiliary function $B$](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/hayman-auxiliary-b.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Interior-radius masses and PGF of the coefficient tilt](boltzmann-size-law.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Proposition VIII.5, Eq. (56), p. 567; proof in Note VIII.9, Eqs. (57)–(59), pp. 567–568](https://ac.cs.princeton.edu/home/AC.pdf).

## Expansion

Formalize Proposition VIII.5 and Note VIII.9 (pp. 567–568), with an additive error uniform in the size index.
