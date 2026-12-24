# Linear propagator and decay from a fixed time

For the linear part of Perron’s system, the operator sending the state at time $s>0$ to the state at time $t\ge s$ is

$$
\Pi(t,s)=\operatorname{diag}\!\left(e^{-\alpha(t-s)},\ e^{-2\alpha(t-s)+h(t)-h(s)}\right),\qquad h(t)=t\sin(\log t).
$$

When $\alpha>1/2$, every solution of this linear system decays exponentially as $t\to\infty$ from a fixed $s$. In the second entry the $t$-dependent factor is bounded by $e^{-(2\alpha-1)t}$, since $h(t)\le t$; the other factor $e^{2\alpha s-h(s)}$ depends on the initial time. This is not an estimate with one prefactor for all starting times.

## Depends on

- [Perron’s triangular system](perrons-triangular-system.md)

## Proof depends on

- [Scalar exponential solution](../../lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Uniqueness for scalar linear equations through an integrating factor](../../../linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)

## Expansion

Attach the scalar differentiation $h^{\prime}(t)=\sin(\log t)+\cos(\log t)$ and its use in the second diagonal integrating factor in the displayed principal matrix on p. 101.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=113), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §3.7, pp. 101–102, principal matrix in the Perron example and the fixed-start decay assertion at the top of p. 102.
