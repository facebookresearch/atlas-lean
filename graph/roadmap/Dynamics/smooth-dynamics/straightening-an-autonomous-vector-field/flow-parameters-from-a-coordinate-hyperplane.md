# Flow parameters from a coordinate hyperplane

Let $M\subseteq\mathbb R^n$ be open, $n\ge1$, and let $f:M\to\mathbb R^n$ be a $C^k$ autonomous vector field with $k\ge1$. Use coordinates in which $0\in M$ and $f(0)=e_1=(1,0,\ldots,0)$. Write $\Phi(t,p)$ for the value at time $t$ of the solution of $\dot x=f(x)$ starting at $p$ at time zero. The map from flow parameters to points is

$$
\Psi(t,z)=\Phi(t,(0,z)),\qquad z\in\mathbb R^{n-1}.
$$

Its open parameter domain is $D=\{(t,z)\in\mathbb R\times\mathbb R^{n-1}:(0,z)\in M,\ t\in I_{(0,z)}\}$, where $I_{(0,z)}$ is the maximal time interval from $(0,z)$. It contains $(0,0)$. The first parameter is elapsed time, and the remaining parameters specify the initial point on the coordinate hyperplane.

## Depends on

- [The flow domain is open](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/is-open-maximal-mflow-domain.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Maximal MFlow Domain](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-domain.md): only parameters in the actual flow domain are used.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=201), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §6.2, pp. 189–190, (6.8)–(6.9) and the construction at the end of p. 190 in the proof of Lemma 6.2.
