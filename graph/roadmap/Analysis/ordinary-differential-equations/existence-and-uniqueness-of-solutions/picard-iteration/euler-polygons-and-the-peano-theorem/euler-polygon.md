# Euler polygon of an initial value problem

Let $f:U\to\mathbb R^n$ be a field on an open set $U\subseteq\mathbb R\times\mathbb R^n$, and consider $x'=f(t,x)$ with initial data $(a,z)$ in a set $D\subseteq U$ on which $f$ is continuous. Take a step size $h>0$ and set $t_j=a+jh$ for $j=0,1,\ldots$. The Euler polygon $P_h$ starts at $P_h(a)=z$. From each mesh point $(t_j,P_h(t_j))$ in $D$, continue by the straight segment

$$
P_h(t_j+u)=P_h(t_j)+u\,f(t_j,P_h(t_j)),\qquad 0\le u\le h.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Uniform partition of an interval](../../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/the-riemann-stieltjes-integral/uniform.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.69) and the interpolation immediately following it, p. 54; §2.2, (2.10), p. 36.

## Related topics

- [The Euler tableau gives the explicit Euler step](../../../../numerical-analysis/discretization-of-differential-equations/runge-kutta-methods/euler-step.md) — the update at the right endpoint of each segment.
