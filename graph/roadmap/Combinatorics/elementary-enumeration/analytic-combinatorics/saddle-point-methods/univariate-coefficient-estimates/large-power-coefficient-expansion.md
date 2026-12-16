# Uniform asymptotic expansion for large-power coefficients

Let $A,B$ be fixed analytic germs at zero with nonnegative Taylor coefficients, with $A$ nonzero, $B(0)>0$, $\gcd\{j:[z^j]B(z)>0\}=1$, and radius of $A$ at least the radius $R$ of $B$. Write $T$ for the spread of $B$. For positive integers $n$ and nonnegative integers $N$, set $\lambda=N/n$. Fix $0<\lambda_-<\lambda_+<T$ and consider $\lambda\in[\lambda_-,\lambda_+]$. Take the unique $\zeta\in(0,R)$ with $\zeta B'(\zeta)/B(\zeta)=\lambda$, and use the radial curvature

$$\xi=\left.\frac{d^2}{dr^2}\big(\log B(r)-\lambda\log r\big)\right|_{r=\zeta}.$$

As $n\to\infty$, uniformly over these integer pairs, the leading estimate is

$$[z^N](A(z)B(z)^n)=\frac{A(\zeta)B(\zeta)^n}{\zeta^{N+1}\sqrt{2\pi n\xi}}\,(1+o(1)).$$

The factor $1+o(1)$ has an asymptotic expansion in integer powers of $1/n$: for every $K\ge0$ it can be written as $\sum_{j=0}^{K}c_j(\lambda)n^{-j}+o(n^{-K})$ uniformly on the specified interval, with $c_0=1$.

## Depends on

- [Spread of a series used in a large power](large-power-spread.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Angular Taylor expansion of the logarithm](logarithm-on-coefficient-circle.md)
- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [The period of a support is the gcd of its gaps](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-period-gcd.md)
- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.2, Theorem VIII.8, Eq. (84) and proof, pp. 587–588; §VIII.8.1, (L1)–(L3), p. 586; §IV.6.1, Lemma IV.1, pp. 266–267 (strict off-axis bound); §VIII.5.1, Eqs. (46)–(48), p. 564 (angle expansion)](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata for p. 588](https://ac.cs.princeton.edu/errata), entry of 30 August 2019: the corrected angular integral uses the normalization $1/(2\pi\zeta^N)$ and the phase $e^{-iN\theta}$. The curvature in (84) itself is radial.

## Expansion

Formalize the expansion of Theorem VIII.8 (pp. 587–588) uniformly on compact ratio intervals, using the corrected angular integral in the p. 588 erratum.
