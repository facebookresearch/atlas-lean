# Uniform asymptotic expansion for large-power coefficients

Let $A,B$ be fixed analytic germs at zero with nonnegative Taylor coefficients, with $A$ nonzero, $B(0)>0$, $\gcd\{j:[z^j]B(z)>0\}=1$, and radius of $A$ at least the radius $R$ of $B$. Write $T$ for the [spread](large-power-spread.md) of $B$. For positive integers $n$ and nonnegative integers $N$, set $\lambda=N/n$. Fix $0<\lambda_-<\lambda_+<T$ and consider $\lambda\in[\lambda_-,\lambda_+]$. Take the [unique](large-power-saddle-radius.md) $\zeta\in(0,R)$ with $\zeta B'(\zeta)/B(\zeta)=\lambda$, and use the radial curvature

$$\xi=\left.\frac{d^2}{dr^2}\big(\log B(r)-\lambda\log r\big)\right|_{r=\zeta}.$$

Then the factor $1+o(1)$ in the [saddle-point estimate](large-power-saddle-point-estimate.md)

$$[z^N](A(z)B(z)^n)=\frac{A(\zeta)B(\zeta)^n}{\zeta^{N+1}\sqrt{2\pi n\xi}}\,(1+o(1))$$

has an asymptotic expansion in integer powers of $1/n$: for every $K\ge0$ it can be written as $\sum_{j=0}^{K}c_j(\lambda)n^{-j}+o(n^{-K})$ as $n\to\infty$, uniformly over these integer pairs, with $c_0=1$.

## Depends on

- [Spread of a series used in a large power](large-power-spread.md)
- [Unique saddle radius for a large power](large-power-saddle-radius.md)
- [Saddle-point estimate for coefficients of large powers](large-power-saddle-point-estimate.md)

## Proof depends on

- [Saddle-point estimate for coefficients of large powers](large-power-saddle-point-estimate.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Angular Taylor expansion of the logarithm](logarithm-on-coefficient-circle.md)
- [Integrability of Gaussian moments of bounded data](../../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Proof outline

The functions $w\mapsto\log B(\zeta e^{w})-\lambda w$ and $A(\zeta e^{w})$ are holomorphic near $w=0$, so by their [Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md) they expand at $w=i\theta$ to any order, with the quadratic term $-\tfrac12 b(\zeta)\theta^2$ of the [angular expansion](logarithm-on-coefficient-circle.md), $b(\zeta)>0$. Substituting $\theta=t/\sqrt n$ in the central range and integrating term by term against the Gaussian, whose [moments are finite](../../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md), gives an expansion in powers of $n^{-1/2}$ whose leading term is the [saddle-point estimate](large-power-saddle-point-estimate.md). By parity, the integrals of odd order vanish, so only integer powers of $1/n$ remain. The constants are uniform for $\zeta$ in the compact set of saddle radii of $[\lambda_-,\lambda_+]$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.2, Theorem VIII.8 (the full expansion in descending powers of $n$ and the uniformity statement) and the end of its proof, p. 588](https://ac.cs.princeton.edu/home/AC.pdf).
