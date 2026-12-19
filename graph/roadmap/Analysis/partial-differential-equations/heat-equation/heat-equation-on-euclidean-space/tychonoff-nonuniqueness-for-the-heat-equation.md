# Tychonoff’s nonuniqueness example for the heat equation

Fix a real $\alpha>1$. Let $g(t)=\exp(-1/t^\alpha)$ for $t>0$ and $g(t)=0$ for $t\le0$. With $g^{(k)}$ the $k$-th ordinary derivative and $g^{(0)}=g$, the series

$$
u(t,x)=\sum_{k=0}^\infty \frac{x^{2k}}{(2k)!}\,g^{(k)}(t)
$$

defines a smooth function on $\mathbb R^2$. It satisfies $\partial_t u=\partial_x^2u$ everywhere and $u(0,x)=0$ for every $x\in\mathbb R$. This is a nonzero solution with the same initial data as the zero solution.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative $1/z$](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Cauchy estimates along a complex line](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)

## Expansion

- Prove that the restriction of $g$ to $(0,\infty)$ extends to a holomorphic function on $\mathbb C\setminus(-\infty,0]$ by $g(z)=\exp(-z^{-\alpha})$, with $z^{-\alpha}=e^{-\alpha\log z}$ for the principal branch of the logarithm (used without proof in Driver, 2003, §45.4, proof of Theorem 45.21, pp. 964–965).
- Prove that for $0<\gamma<1$ the number $\beta(\gamma)=\min\{\cos(\alpha\theta):r>0,\ -\pi<\theta<\pi,\ |re^{i\theta}-t|=\gamma t\}$ does not depend on $t>0$, and that $\beta(\gamma)\to1$ as $\gamma\to0$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21 with Figure 45.3, p. 964).
- Prove that there is $\gamma\in(0,1)$ such that $|g(z)|\le\exp(-t^{-\alpha}/2)$ for every $t>0$ and every $z$ with $|z-t|=\gamma t$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21, p. 964).
- Prove that for such $\gamma$, $|g^{(k)}(t)|\le k!\,(\gamma t)^{-k}\exp(-t^{-\alpha}/2)$ for every $t>0$ and every $k\ge0$ (Driver, 2003, §45.4, proof of Theorem 45.21, (45.16), p. 965).
- Prove that, for $\gamma$ as in the previous step, for $t>0$ the series converges absolutely with $|u(t,x)|\le\exp\bigl(x^2/(\gamma t)-t^{-\alpha}/2\bigr)$ (Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that $u(t,x)\to0$ as $t\downarrow0$ uniformly for $x$ in compact subsets of $\mathbb R$ (Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that the series may be differentiated term by term any number of times in $t$ and $x$, each differentiated series converging uniformly on compact subsets of $\mathbb R^2$ (stated without proof in Driver, 2003, §45.4, proof of Theorem 45.21, p. 965).
- Prove that the term-by-term second $x$-derivative of the series equals its term-by-term $t$-derivative (Driver, 2003, §45.4, proof of Theorem 45.21, (45.14)–(45.15), pp. 963–965).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.4, Theorem 45.21, (45.12)–(45.13), p. 963, and proof through (45.16), pp. 963–965 (all $\alpha>1$).
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis lecture notes, June 18, 2014, §5.1.4, Example 5.7, p. 133 (Tychonoff’s construction with $\alpha=2$).

## Related topics

- [Uniqueness for the heat equation under a Gaussian growth bound](uniqueness-under-gaussian-growth.md)
