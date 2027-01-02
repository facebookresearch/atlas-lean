# The Chebyshev polynomial at the image of the origin under the map of an interval onto [−1, 1]

Let $0 < a < c$ be real numbers and let $m$ be a natural number. Put $\kappa = c/a$, $\rho = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$ and $x_0 = (c + a)/(c - a)$, the image of $0$ under the affine map $t \mapsto (c + a - 2t)/(c - a)$ that sends $[a, c]$ onto $[-1, 1]$. Let $T_m$ be the [Chebyshev polynomial of the first kind](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/chebyshev-t.md) with real coefficients, at the integer index $m$. Then $x_0 > 1$ and

$$T_m(x_0) = \frac{\rho^{-m} + \rho^{m}}{2}, \qquad \frac{1}{T_m(x_0)} = \frac{2\rho^m}{1 + \rho^{2m}} \le 2\rho^m.$$

## Depends on

- [Chebyshev polynomial of the first kind](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/chebyshev-t.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Closed form of a Chebyshev polynomial at a point t ≥ 1](../../../Algebra/orthogonal-polynomials/chebyshev-polynomials-of-the-first-kind/closed-form-at-a-point-at-least-one.md), applied at $t = x_0$, where $x_0 + \sqrt{x_0^2 - 1} = 1/\rho$.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, pp. 209–210: the closed form (6.111) and the form of the optimal polynomial (6.113) for an exterior point to the left of the interval, p. 210.
