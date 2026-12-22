# Euler–Poisson–Darboux equation for spherical means of waves

Let $u$ be a classical solution of the unit-speed wave equation in $n\ge 2$ space dimensions, with initial displacement $f$ and velocity $g$. Fix $x\in\mathbb R^n$. The mean $U(t,r)=M_r\bigl(u(t,\cdot)\bigr)(x)$ satisfies, for $r>0$,

$$
\partial_t^2U(t,r)=\frac{1}{r^{n-1}}\partial_r\!\left(r^{n-1}\partial_r U(t,r)\right).
$$

Its initial displacement and velocity as functions of the radius are $U(0,r)=M_rf(x)$ and $\partial_tU(0,r)=M_rg(x)$.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Spherical mean](spherical-mean.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

- Prove that a closed ball in $\mathbb R^n$ is a manifold with smooth boundary whose boundary is the sphere bounding it (stated without proof in Driver, 2003, Example 22.21, item 2, p. 528).
- Prove that for a $C^1$ vector field $Z$ on a neighborhood of a closed ball $B$ in $\mathbb R^n$, the flux of $Z$ through the sphere bounding $B$ equals $\int_B \nabla \cdot Z\, dx$ (Driver, 2003, Theorem 22.25, p. 530).
- Prove that for a nonnegative [measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) function $f$ on $\mathbb R^n$, $\int_{\mathbb R^n} f\, dm = \int_{[0,\infty) \times S^{n-1}} f(r\omega)\, r^{n-1}\, dr\, d\sigma(\omega)$ (Driver, 2003, Theorem 22.14, (22.3), p. 519).
- Prove that $\partial_r U(t, r) = \frac{1}{\sigma(S^{n-1})\, r^{n-1}} \int_{|y| \le r} \Delta u(t, x + y)\, dy$ for $r > 0$ (Driver, 2003, second proof of Theorem 47.6, p. 981).
- Prove that $\frac{1}{r^{n-1}} \partial_r\bigl(r^{n-1} \partial_r U(t, r)\bigr)$ is the mean of $\Delta u(t, \cdot)$ over the sphere of radius $r$ about $x$ (Driver, 2003, second proof of Theorem 47.6, p. 981).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=202), UCSD lecture notes, June 9, 2003, §47.4, Theorem 47.6 and its second proof, pp. 980–981.
- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=533), UCSD lecture notes, June 9, 2003, §22.1, Theorem 22.14 and (22.3), p. 519; §22.3, Example 22.21, item 2, p. 528; §22.4, Theorem 22.25 and (22.20), p. 530.
