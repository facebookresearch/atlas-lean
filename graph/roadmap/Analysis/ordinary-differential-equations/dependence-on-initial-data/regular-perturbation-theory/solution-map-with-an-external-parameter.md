# Solution map with an external parameter

Let $U\subseteq\mathbb R\times\mathbb R^n$ and $\Lambda\subseteq\mathbb R^p$ be open, and let $f:U\times\Lambda\to\mathbb R^n$ be continuously differentiable. For starting data $(s,x)\in U$ and a fixed parameter $\lambda\in\Lambda$, write $\phi(t,s,x,\lambda)$ for the value at time $t$ of the unique maximal solution $y$ of

$$
y'(t)=f(t,y(t),\lambda),\qquad y(s)=x.
$$

Its domain consists of the quadruples $(t,s,x,\lambda)$ with $(s,x)\in U$, $\lambda\in\Lambda$, and $t$ in the maximal solution interval $I_{(s,x,\lambda)}$. The $C^1$ field is locally Lipschitz in the state. The parameter is kept constant during the evolution; $s$ and $t$ denote the starting and observation times, respectively.

## Depends on

- [Is MIntegral Curve On maximal MIntegral Curve](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/is-mintegral-curve-on-maximal-mintegral.md): the maximal integral curve solves that time–state system on its interval.
- [Maximality of the curve](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/eq-on-maximal-mintegral-curve.md): uniqueness for the autonomous time–state field $(1,f(t,y,\lambda))$ at fixed $\lambda$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): the state and the external parameter lie in finite-dimensional real spaces.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): the time–state and parameter domains are open in their Euclidean topologies.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=58), AMS Graduate Studies in Mathematics 140, author's preliminary version, §2.4, p. 47, (2.53)–(2.54) and Theorem 2.11; §2.6, Theorem 2.13, p. 51, for the maximal interval.
