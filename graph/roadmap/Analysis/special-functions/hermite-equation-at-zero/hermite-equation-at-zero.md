# Hermite’s equation and its normalized series at zero

Hermite’s differential equation of real order $n$ is

$$y''(x)-2x y'(x)+2n y(x)=0.$$

A power-series solution at zero is a solution represented near $0$ by a convergent real series $y(x)=\sum_{k=0}^{\infty}a_k x^k$. Define $U_n$ and $V_n$ by summing in order the series with coefficients $a_{k+2}=2(k-n)a_k/((k+2)(k+1))$, starting at $(a_0,a_1)=(1,0)$ and $(0,1)$, respectively.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the ordinary first and second derivatives in one real variable.
- [Convergence of a series in order](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): take the partial sums in ascending powers of $x$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.2, Example 7.2.3, pp. 339–340 (the equation and series about zero, then the two choices of initial coefficients); §7.1.3, equation (7.2), p. 330, for the first two Taylor coefficients.
