# Denominator recurrence for a rational generating function

Let $A,B\in\mathbb C[z]$ be relatively prime polynomials with $A\ne0$ and $B(0)\ne0$. Write $b_j=[z^j]B(z)$, let $d=\deg B$, and let $u_n$ be the coefficient of $z^n$ in the expansion of $A(z)/B(z)$ at zero. For every integer $n>\deg A$,

$$
\sum_{j=0}^{\min(d,n)} b_j\,u_{n-j}=0.
$$

## Depends on

- [Wiman Taylor coefficient](../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Taylor Coeff mul](../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-coeff-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§IV.5.1, p. 255, the coefficient calculation and unnumbered recurrence immediately before Theorem IV.9](https://ac.cs.princeton.edu/home/AC.pdf).
