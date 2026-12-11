# Global existence with a time-integrable spatial Lipschitz rate

Let $n\ge1$, $t_0<T$, and let $f:U\to\mathbb R^n$ be continuous on an open set $U\subseteq\mathbb R\times\mathbb R^n$ containing $[t_0,T]\times\mathbb R^n$. Suppose $f(t,\cdot)$ is locally Lipschitz in the state variable. Take its spatial Lipschitz rate over the **entire** state space at each time in the slab:

$$
L(t)=\sup_{\substack{u,v\in\mathbb R^n\\u\ne v}}\frac{\lVert f(t,u)-f(t,v)\rVert}{\lVert u-v\rVert}.
$$

If $\int_{t_0}^T L(t)\,dt<\infty$, then for each $x_0\in\mathbb R^n$ the initial value problem $x'=f(t,x)$, $x(t_0)=x_0$, has a unique classical solution on the full interval $[t_0,T]$, with one-sided derivatives at its endpoints. This requires an integrable rate in time, not a single Lipschitz constant valid throughout the slab.

In particular, if $U=\mathbb R\times\mathbb R^n$ and $\int_{-R}^{R}L(t)\,dt<\infty$ for every $R>0$, the solution from any initial time and state is defined for all real times.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): a classical solution is continuously differentiable on its time interval.

## Proof sketch

Use the complete space of all continuous paths $z:[t_0,T]\to\mathbb R^n$ with the supremum norm. The Picard map is

$$
(Kz)(t)=x_0+\int_{t_0}^t f(s,z(s))\,ds.
$$

The integrand is continuous along each path. Because the slab contains every state, there is no ball in which one must first confine $Kz$. Put $A(t)=\int_{t_0}^t L(s)\,ds$. Subtracting two integral equations for the iterates and applying the spatial bound under the integral gives inductively

$$
\lVert K^m z(t)-K^m w(t)\rVert\le \frac{A(t)^m}{m!}\,\lVert z-w\rVert_\infty.
$$

Indeed the induction step integrates $L(s)A(s)^m/m!$, giving $A(t)^{m+1}/(m+1)!$. The resulting Lipschitz bounds with $A(T)$ tend to zero, so $K$ has a fixed point. Two fixed points would have distance at most $A(T)^m/m!$ times their distance for every $m$, and hence coincide. A fixed point is a classical solution by the fundamental theorem of calculus, and integration of the differential equation shows the converse. The same argument backwards from the initial time and uniqueness on overlapping finite intervals give the whole-line conclusion.

## Proof depends on

- [Fixed points of maps whose iterates have null Lipschitz constants](../../fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md): apply to the Picard map on the full continuous-path space.
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the factorial bounds are terms of a convergent exponential series.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): differentiate the time integral of the continuous field along its fixed path.

## Related topics

- [Global existence and uniqueness for globally Lipschitz ODEs](ode-global-exists-of-global-lipschitz.md): allows a Banach state space but assumes one uniform Lipschitz constant in time.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), author’s AMS-authorized preliminary version (preface April 2012), [§2.3, Corollary 2.6, (2.32), printed p. 41](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=52); [Theorem 2.5, Picard-iterate estimate (2.29), pp. 40–41](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=51), using [Theorem 2.4, pp. 39–40](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=50).
