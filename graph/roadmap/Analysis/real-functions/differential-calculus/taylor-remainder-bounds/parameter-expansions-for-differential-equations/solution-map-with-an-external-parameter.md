# Solution map with an external parameter

Let $U\subseteq\mathbb R\times\mathbb R^n$ and $\Lambda\subseteq\mathbb R^p$ be open, and let $f:U\times\Lambda\to\mathbb R^n$ be continuously differentiable. For starting data $(s,x)\in U$ and a fixed parameter $\lambda\in\Lambda$, write $\phi(t,s,x,\lambda)$ for the value at time $t$ of the local solution $y$ specified by

$$
y'(t)=f(t,y(t),\lambda),\qquad y(s)=x.
$$

The parameter is kept constant during the evolution; $s$ and $t$ denote the starting and observation times, respectively.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md): the state and the external parameter lie in finite-dimensional real spaces.
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): the time–state and parameter domains are open in their Euclidean topologies.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=58), AMS Graduate Studies in Mathematics 140, §2.4, p. 47, (2.53)–(2.54) and Theorem 2.11.
