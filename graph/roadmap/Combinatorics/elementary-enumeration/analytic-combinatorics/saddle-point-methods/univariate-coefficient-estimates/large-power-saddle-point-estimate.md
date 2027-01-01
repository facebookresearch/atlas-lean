# Saddle-point estimate for coefficients of large powers

Let $A,B$ be fixed analytic germs at zero with nonnegative Taylor coefficients, with $A$ nonzero, $B(0)>0$, $\gcd\{j:[z^j]B(z)>0\}=1$, and radius of $A$ at least the radius $R$ of $B$. Write $T$ for the [spread](large-power-spread.md) of $B$. For positive integers $n$ and nonnegative integers $N$, set $\lambda=N/n$. Fix $0<\lambda_-<\lambda_+<T$ and consider $\lambda\in[\lambda_-,\lambda_+]$. Take the [unique](large-power-saddle-radius.md) $\zeta\in(0,R)$ with $\zeta B'(\zeta)/B(\zeta)=\lambda$, and use the radial curvature

$$\xi=\left.\frac{d^2}{dr^2}\big(\log B(r)-\lambda\log r\big)\right|_{r=\zeta}.$$

As $n\to\infty$, uniformly over these integer pairs,

$$[z^N](A(z)B(z)^n)=\frac{A(\zeta)B(\zeta)^n}{\zeta^{N+1}\sqrt{2\pi n\xi}}\,(1+o(1)).$$

## Depends on

- [Spread of a series used in a large power](large-power-spread.md)
- [Unique saddle radius for a large power](large-power-saddle-radius.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Off-axis decrease on the saddle circle of a large power](large-power-circle-modulus.md)
- [Angular Taylor expansion of the logarithm](logarithm-on-coefficient-circle.md)
- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Proof outline

By Cauchy's formula on the circle $|z|=\zeta$, the coefficient is $\frac{1}{2\pi\zeta^N}\int_{-\pi}^{\pi}A(\zeta e^{i\theta})B(\zeta e^{i\theta})^ne^{-iN\theta}\,d\theta$. After factoring out $B(\zeta)^n/\zeta^N$, the outer arc $\theta_1\le|\theta|\le\pi$ contributes $O(\exp(-cn))$, while $\theta_0\le|\theta|\le\theta_1$ with $\theta_0=n^{-2/5}$ contributes $O(\exp(-c'n^{1/5}))$, for uniform $c,c'>0$. On $|\theta|\le\theta_0$ the angular Taylor expansion turns the integrand into a Gaussian in $\theta$, and completing its tails gives the estimate. The constants are uniform for $\zeta$ in the compact set of saddle radii of $[\lambda_-,\lambda_+]$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.2, Theorem VIII.8, Eq. (84), the uniformity statement after it and its proof, pp. 587–588; §VIII.8.1, conditions (L1)–(L3), p. 586](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata](https://ac.cs.princeton.edu/errata), entry for p. 588: the angular integral of the proof has the normalization $1/(2\pi\zeta^N)$ and the phase $e^{-iN\theta}$.
