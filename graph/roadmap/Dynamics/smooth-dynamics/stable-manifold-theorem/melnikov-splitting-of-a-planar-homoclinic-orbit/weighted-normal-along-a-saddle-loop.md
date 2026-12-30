# The bounded adjoint line along a planar saddle loop

Let $\gamma:\mathbb R\to U$ be a nonconstant solution of $\gamma'=f(\gamma)$ for a smooth field on an open set $U\subseteq\mathbb R^2$. Assume $\gamma(s)\to p\in U$ at both ends, $f(p)=0$ and $Df(p)$ has eigenvalues $\lambda_s<0<\lambda_u$. Put $F=f\circ\gamma$, $A=Df\circ\gamma$, $J(x,y)=(-y,x)$ and

$$
w(s)=\exp\!\left(-\int_0^s\operatorname{div} f(\gamma(r))\,dr\right),\qquad
\psi(s)=w(s)JF(s).
$$

The solutions of the adjoint equation $z'=-A^{\mathsf T}z$ bounded on $\mathbb R$ form the line spanned by $\psi$. For any $0<\alpha<\lambda_u$ and $0<\beta<-\lambda_s$ there is a constant $C$ such that for $t\ge0$,

$$
\|\psi(t)\|\le C e^{-\alpha t},\qquad \|\psi(-t)\|\le C e^{-\beta t}.
$$

Its pairing with a solution of $\xi'=A\xi+b$ on either half-line, for a continuous planar forcing $b$, obeys the following transport law. Write $u\wedge v=u_1v_2-u_2v_1$ and $y=F\wedge\xi$. Then

$$
y'=(\operatorname{div} f\circ\gamma)y+F\wedge b,\qquad
(\psi\cdot\xi)'=(wy)'=w(F\wedge b).
$$

If $\xi$ is bounded on that half-line, $w(s)y(s)$ tends to zero at its infinite end. No bound on $w$ alone is assumed.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Divergence](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Planar determinant](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md): the unperturbed local stable and unstable charts.
- [Product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Uniqueness for homogeneous linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

- Characterization of the bounded adjoint line.
- Forward decay estimate for $\psi$.
- Backward decay estimate for $\psi$.
- The determinant–trace identity for planar linear maps.

## Sources

The adjoint characterization and estimates are derived here. For the transport equation for $y=F\wedge\xi$, see [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, §13.3, (13.17), p. 336 and Problem 13.1; for the weight convention, (13.20)–(13.22), p. 337)][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
