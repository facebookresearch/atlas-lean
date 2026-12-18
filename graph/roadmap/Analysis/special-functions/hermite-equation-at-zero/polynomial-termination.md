# Polynomial termination for Hermite’s equation

Let $n$ be a positive integer and consider the power-series solutions of $y''-2xy'+2ny=0$ normalized at zero. If $n$ is even, the solution $U_n$ with $U_n(0)=1$ and $U_n'(0)=0$ is a polynomial: all its coefficients above degree $n$ vanish. If $n$ is odd, the same conclusion holds for $V_n$, the solution with $V_n(0)=0$ and $V_n'(0)=1$.

For instance, the even solution at order four is

$$U_4(x)=1-4x^2+\tfrac43 x^4.$$

## Depends on

- [Hermite’s equation and its normalized series at zero](hermite-equation-at-zero.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): here the coefficients are real.

## Proof depends on

- [Even and odd coefficients of a Hermite series solution](parity-coefficient-recurrence.md): at $k=n$ the factor $k-n$ vanishes, so every subsequent coefficient of that parity vanishes. The initial normalization sets the other parity to zero.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.2, Example 7.2.3, p. 340, final paragraph before §7.2.1 (positive integer orders and the explicit order-four polynomial).
