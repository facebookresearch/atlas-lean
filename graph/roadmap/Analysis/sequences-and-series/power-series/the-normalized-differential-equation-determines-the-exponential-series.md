# The normalized differential equation determines the exponential series

Let $f(z)=\sum_{n=0}^\infty c_n z^n$ be a complex power series with positive radius of convergence. If $f(0)=1$ and $f'(z)=f(z)$ on a neighborhood of $0$, then $c_n=1/n!$ for every $n\ge 0$. Conversely, these coefficients give a series with the stated initial value and derivative. Its radius of convergence is infinite, and its sum at each $z\in\mathbb C$ is $e^z$.

## Depends on

- [Analytic initial-value problem in the complex domain](../../complex-analysis/differential-equations-in-the-complex-domain/analytic-initial-value-problem.md): the scalar equation has right-hand side equal to the unknown and initial value $1$ at $0$.
- [Complex derivative at a point](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md): the derivative is taken in the complex variable.
- [Taylor Series](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-series.md): the formal coefficients here are in one variable at zero; positive radius additionally means that their series converges for every $|z|<r$ for some $r>0$.

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): work on a smaller disc of radius $s$. Convergence at a positive radius $r>s$ inside the given disc bounds $|c_n|r^n$, so a geometric majorant gives local normal convergence. Differentiation replaces $c_nz^n$ by $nc_nz^{n-1}$ for $n\ge1$.
- [The divided differences at the base point are the Taylor coefficients](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/iterate-dslope-self.md): each divided difference at zero removes one coefficient: away from zero subtract the constant term and divide by $z$, then take the value at zero by continuity. Comparing the coefficients of $f$ and $f'$ gives $(n+1)c_{n+1}=c_n$; starting with $c_0=1$ gives the factorial denominators.
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): use the convergence of the factorial series at every complex argument. Directly, beyond any integer $N>2|z|$, the absolute terms decrease by at least a factor of two at each step.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the factorial-series sum $F$ satisfies $F'=F$ by termwise differentiation, while $(e^z)'=e^z$. Since $e^z$ never vanishes, the quotient rule gives $(F/e^z)'=0$ on $\mathbb C$.
- [A function with zero derivative on a region is constant](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): the quotient is constant on $\mathbb C$ and has value $1$ at the origin, so $F(z)=e^z$ everywhere.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=48), v1.10 (November 5, 2026), §2.4.3, Proposition 2.4.6 and proof, printed pp. 48–49. A direct check of the radius is posed as Exercise 2.4.8 on p. 49.
- Pinned Mathlib: [uniqueness for a formal power series with the specified derivative and constant coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Exp.lean#L85-L92).
