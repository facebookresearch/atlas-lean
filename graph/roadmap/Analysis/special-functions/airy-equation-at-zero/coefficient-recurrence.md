# Coefficient recurrence for Airy’s equation at zero

Suppose $y(x)=\sum_{j=0}^{\infty}a_j x^j$ near $0$ is a real power-series solution of $y''(x)=xy(x)$. The coefficients $a_0$ and $a_1$ are free. The remaining coefficients are determined by

$$
a_2=0,\qquad a_{j+3}=\frac{a_j}{(j+3)(j+2)}\quad (j\geq0).
$$

In particular $a_{3n+2}=0$ for every integer $n\geq0$.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md)
- [Convergence of a series in order](../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md): at each $x$ the series is summed in ascending degree.

## Proof depends on

- [Interchange of limits and derivatives at interior points](../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): the differentiation step concerns the polynomial partial sums near zero.

## Expansion

Attach termwise differentiation for a real power series inside its interval of convergence and uniqueness of its coefficients, used when Lebl compares powers in §7.2, Example 7.2.2, p. 337.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 336–337, especially the constant term and recurrence on p. 337; §7.1.3, equation (7.2), p. 330, and §7.1.4, p. 331, for coefficient identification and termwise differentiation.
