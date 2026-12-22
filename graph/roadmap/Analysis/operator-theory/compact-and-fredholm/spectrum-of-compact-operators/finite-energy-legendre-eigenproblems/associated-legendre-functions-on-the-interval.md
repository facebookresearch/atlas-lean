# Associated Legendre functions on the interval

For integers $0\le m\le n$ and $-1<x<1$, use the convention

$$
P_n^m(x)=\frac{(-1)^m}{2^n n!}(1-x^2)^{m/2}\frac{d^{\,n+m}}{dx^{\,n+m}}(x^2-1)^n.
$$

The order-zero member $P_n=P_n^0$ is the ordinary Legendre polynomial. Equivalently the order-$m$ function is $(-1)^m(1-x^2)^{m/2}P_n^{(m)}(x)$, where the superscript in parentheses denotes differentiation.

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, the two formulas for the Legendre functions and the convention for order zero.
- Victor Ivrii, [*Partial Differential Equations*, §8.1.1, (8.1.11) and (8.1.13), p. 271](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), Toronto PDF build of 28 January 2026, read 16 December 2026 (preface dated 7 June 2021). These formulas specify the unshifted ordinary polynomial and the sign and normalization of its associated functions.

## Related topics

- [Shifted Legendre polynomials](../../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md)
