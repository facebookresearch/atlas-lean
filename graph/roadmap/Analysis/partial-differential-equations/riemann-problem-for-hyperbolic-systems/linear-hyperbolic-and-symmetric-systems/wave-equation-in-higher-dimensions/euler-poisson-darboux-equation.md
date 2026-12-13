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

Attach the divergence theorem on a ball and the polar integration formula used in the second proof of Theorem 47.6 (Driver, p. 981).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=202), UCSD lecture notes, June 9, 2003, §47.4, Theorem 47.6 and its second proof, pp. 980–981.
