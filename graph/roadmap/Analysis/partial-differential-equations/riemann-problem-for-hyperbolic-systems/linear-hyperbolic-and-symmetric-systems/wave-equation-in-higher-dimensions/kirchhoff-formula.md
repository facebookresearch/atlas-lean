# Kirchhoff’s formula for the three-dimensional wave equation

Let $f\in C^3(\mathbb R^3)$ and $g\in C^2(\mathbb R^3)$ be the initial displacement and velocity. Using the spherical mean $M_t$, set

$$
u(t,x)=\frac{\partial}{\partial t}\big(tM_tf(x)\big)+tM_tg(x),\qquad (t,x)\in\mathbb R\times\mathbb R^3.
$$

Then $u\in C^2(\mathbb R\times\mathbb R^3)$, $u_{tt}=\Delta_xu$, $u(0,x)=f(x)$ and $u_t(0,x)=g(x)$.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spherical mean](spherical-mean.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

- Write $S_t(\xi)=\sin(t|\xi|)/|\xi|$ for $\xi\ne0$ and $S_t(0)=t$. Prove that the surface measure $\sigma_t$ on the sphere of radius $t > 0$ about $0$ in $\mathbb R^3$ has Fourier transform $\hat\sigma_t(\xi) = \int e^{-ix\cdot\xi}\, d\sigma_t(x) = 4\pi t S_t(\xi)$ (Driver, 2003, Example 32.19, p. 693).
- Prove that for $g \in C^2_c(\mathbb R^3)$ the spatial Fourier transform of $x \mapsto t M_t g(x)$ is $\hat g(\xi) S_t(\xi)$ (Driver, 2003, first proof of Proposition 33.4, pp. 713–714).
- Prove that the zero-displacement term $\hat u(t, \xi) = \hat g(\xi) S_t(\xi)$ satisfies $\partial_t^2 \hat u + |\xi|^2 \hat u = 0$ with $\hat u(0, \xi) = 0$ and $\partial_t \hat u(0, \xi) = \hat g(\xi)$, the transformed wave equation (Driver, 2003, first proof of Proposition 33.4, p. 714).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=727), UCSD lecture notes, June 9, 2003, §33.4, (33.20) and Proposition 33.4, pp. 713–715, with §32.5, Example 32.19, p. 693 (first proof).

## Related topics

- [Wave propagators as spherical means in three dimensions](wave-propagators-as-spherical-means-in-three-dimensions.md)
