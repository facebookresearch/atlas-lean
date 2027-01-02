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

- Prove that the restriction of $g$ to $(0,\infty)$ extends to a holomorphic function on $\mathbb C\setminus(-\infty,0]$ by $g(z)=\exp(-z^{-\alpha})$, with $z^{-\alpha}=e^{-\alpha\log z}$ for the principal branch of the logarithm (used without proof in Driver, 2003, §45.4, proof of Theorem 45.21, pp. 964–965).
- Prove that for $0<\gamma<1$ the number $\beta(\gamma)=\min\{\cos(\alpha\theta):r>0,\ -\pi<\theta<\pi,\ |re^{i\theta}-t|=\gamma t\}$ does not depend on $t>0$, and that $\beta(\gamma)\to1$ as $\gamma\to0$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21 with Figure 45.3, p. 964).
- Prove that there is $\gamma\in(0,1)$ such that $|g(z)|\le\exp(-t^{-\alpha}/2)$ for every $t>0$ and every $z$ with $|z-t|=\gamma t$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21, p. 964).
- Prove that for such $\gamma$, $|g^{(k)}(t)|\le k!\,(\gamma t)^{-k}\exp(-t^{-\alpha}/2)$ for every $t>0$ and every $k\ge0$ (Driver, 2003, §45.4, proof of Theorem 45.21, (45.16), p. 965).
- Prove that, for $\gamma$ as in the previous step, for $t>0$ the series converges absolutely with $|u(t,x)|\le\exp\bigl(x^2/(\gamma t)-t^{-\alpha}/2\bigr)$ (Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that $u(t,x)\to0$ as $t\downarrow0$ uniformly for $x$ in compact subsets of $\mathbb R$ (Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that the series may be differentiated term by term any number of times in $t$ and $x$, each differentiated series converging uniformly on compact subsets of $\mathbb R^2$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that the term-by-term second $x$-derivative of the series equals its term-by-term $t$-derivative (Driver, 2003, §45.4, proof of Theorem 45.21, (45.14)–(45.15), pp. 963–965).

## Related topics

- [Uniqueness for the heat equation under a Gaussian growth bound](uniqueness-under-gaussian-growth.md)

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, §45.4, Theorem 45.21, (45.12)–(45.13), p. 963, and proof through (45.16), pp. 963–965 (all $\alpha>1$) (not read; unverified).
- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis lecture notes, June 18, 2014, §5.1.4, Example 5.7, p. 133 (Tychonoff’s construction with $\alpha=2$) (not read; unverified).
- The statement and its proof, with the growth bound, are derived here from the linked pages.
