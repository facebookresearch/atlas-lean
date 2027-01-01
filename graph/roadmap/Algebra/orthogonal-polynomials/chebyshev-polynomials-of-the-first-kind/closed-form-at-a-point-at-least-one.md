# Closed form of a Chebyshev polynomial at a point t ≥ 1

Let $m$ be a natural number and let $T_m$ be the [Chebyshev polynomial of the first kind](chebyshev-t.md) with real coefficients, at the integer index $m$. For every real number $t \ge 1$,

$$T_m(t) = \frac{1}{2}\left[\left(t + \sqrt{t^2 - 1}\right)^m + \left(t + \sqrt{t^2 - 1}\right)^{-m}\right].$$

Since $\left(t + \sqrt{t^2 - 1}\right)\left(t - \sqrt{t^2 - 1}\right) = 1$, the second term equals $\left(t - \sqrt{t^2 - 1}\right)^m$.

## Depends on

- [Chebyshev polynomial of the first kind](chebyshev-t.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Chebyshev polynomials at a hyperbolic cosine](t-real-cosh.md), applied at $\theta = \log\left(t + \sqrt{t^2 - 1}\right) \ge 0$, the inverse hyperbolic cosine of $t$, for which $\cosh\theta = t$ and $e^{\theta} = t + \sqrt{t^2 - 1}$.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, (6.110) and (6.111), p. 209.
