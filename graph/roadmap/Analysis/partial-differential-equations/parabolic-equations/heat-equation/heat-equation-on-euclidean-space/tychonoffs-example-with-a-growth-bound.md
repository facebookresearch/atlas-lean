# Tychonoff's nonuniqueness example for the heat equation, with its growth

Fix a real $\alpha>1$. Let $g(t)=\exp(-t^{-\alpha})$ for $t>0$ and $g(t)=0$ for $t\le0$. With $g^{(k)}$ the $k$-th ordinary derivative and $g^{(0)}=g$, the series

$$
u(t,x)=\sum_{k=0}^\infty\frac{x^{2k}}{(2k)!}\,g^{(k)}(t)
$$

converges for every $(t,x)\in\mathbb R^2$ and defines a smooth function on $\mathbb R^2$. It satisfies $\partial_tu=\partial_x^2u$ everywhere and $u(t,x)=0$ for every $t\le0$ and every $x\in\mathbb R$, in particular $u(0,x)=0$; and $u(t,0)=g(t)>0$ for $t>0$. So it is a nonzero solution with the same initial data as the zero solution. Moreover, for constants $\vartheta\in(0,1)$ and $c>0$ that depend only on $\alpha$,

$$
|u(t,x)|\le\exp\bigl(x^2/(\vartheta t)-c\,t^{-\alpha}\bigr)\qquad(t>0,\ x\in\mathbb R),
$$

so for each $t>0$ the solution grows at most like $\exp(x^2/(\vartheta t))$ in $x$. Consequently, by [uniqueness under a Gaussian growth bound](uniqueness-under-gaussian-growth.md), there are no constants $C,a>0$ with $|u(t,x)|\le C\exp(ax^2)$ for all $t>0$ and all sufficiently large $|x|$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Derivative bounds for the flat function exp(−t^(−α))](derivative-bounds-for-a-flat-function.md)
- [Estimates for Tychonoff's series](estimates-for-tychonoffs-series.md)
- [Interchange of limits and derivatives at interior points](../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the flatness of $g$ at $0$ and the derivatives at $t=0$.
- [Uniqueness for the heat equation under a Gaussian growth bound](uniqueness-under-gaussian-growth.md), for the last assertion.

## Expansion

A good expansion gives a page for the gluing of a function that is smooth for $t>0$, with all derivatives tending to $0$ at $t=0$, to the zero function for $t\le0$.

## Related topics

- [Uniqueness for the heat equation under a Gaussian growth bound](uniqueness-under-gaussian-growth.md)

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, §45.4, Theorem 45.21, (45.12)–(45.13), p. 963, and proof through (45.16), pp. 963–965 (all $\alpha>1$) (not read; unverified).
- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis lecture notes, June 18, 2014, §5.1.4, Example 5.7, p. 133 (Tychonoff’s construction with $\alpha=2$) (not read; unverified).
- The statement and its proof, with the growth bound, are derived here from the linked pages.
