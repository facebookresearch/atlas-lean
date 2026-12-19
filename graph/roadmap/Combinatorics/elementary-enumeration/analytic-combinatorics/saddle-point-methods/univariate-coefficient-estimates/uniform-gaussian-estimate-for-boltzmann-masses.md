# Uniform Gaussian estimate for Boltzmann size masses

Let $G$ have nonnegative Taylor coefficients and radius of convergence $0<\rho\le+\infty$. Assume Hayman admissibility at $\rho$, using finite-radius admissibility for $\rho<+\infty$ and entire admissibility otherwise. For $0<r<\rho$, let $X_r$ have the coefficient tilt $\mu_{G,\log r}$, and write $a,b$ for the Hayman auxiliary functions. As $r\uparrow\rho$,

$$\mathbb P(X_r=k)=\frac{1}{\sqrt{2\pi b(r)}}\left(e^{-(k-a(r))^2/(2b(r))}+\varepsilon_r(k)\right),\qquad\sup_{k\ge0}|\varepsilon_r(k)|\longrightarrow0,$$

where $k$ ranges over the nonnegative integers.

## Depends on

- [Hayman-admissible function (finite radius)](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/is-hayman-admissible.md)
- [Hayman admissibility for entire functions](entire-hayman-admissibility.md)
- [Tilted coefficient measure](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-tilted-measure.md)
- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Hayman auxiliary function $B$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-b.md)

## Proof depends on

- [Angular integral for the masses of the coefficient tilt](angular-integral-for-boltzmann-masses.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Proof outline

Write the mass as the angular integral and split it at the cutoff $\theta_0(r)$ of the admissibility conditions. The decay condition makes the part $|\theta|\ge\theta_0$ of order $o(G(r)/\sqrt{b(r)})$, uniformly in $k$. On $|\theta|\le\theta_0$ the locality condition replaces $G(re^{i\theta})e^{-ik\theta}$ by $G(r)e^{i(a(r)-k)\theta-b(r)\theta^2/2}$ with a relative error $o(1)$, uniformly in $k$. After the substitution $t=\theta\sqrt{b(r)/2}$ the central integral extends to a complete Gaussian integral with an $o(1)$ error, as in the tails completion for the coefficients of admissible functions. The Gaussian integral $\int_{-\infty}^{\infty}e^{-t^2+ict}\,dt=\sqrt\pi\,e^{-c^2/4}$ with $c=(a(r)-k)\sqrt{2/b(r)}$ gives the estimate.

## Related topics

- [Hayman coefficient asymptotic at finite radius](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-coefficient-asymptotic.md)
- [Coefficient asymptotic for an admissible entire function](entire-hayman-coefficient-estimate.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Proposition VIII.5, Eq. (56), p. 567; its proof in Note VIII.9, Eqs. (57)–(59), pp. 567–568; the proof of Theorem VIII.4, steps (i)–(iii), Eqs. (51)–(54), pp. 565–566](https://ac.cs.princeton.edu/home/AC.pdf).
