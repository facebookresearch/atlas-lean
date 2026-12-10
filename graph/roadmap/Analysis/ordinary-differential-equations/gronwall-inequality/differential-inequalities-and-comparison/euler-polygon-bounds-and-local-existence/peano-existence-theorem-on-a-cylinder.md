# Peano existence theorem on a cylinder

Choose $r,T>0$ and initial data $(a,z)$ in an open set $U\subseteq\mathbb R\times\mathbb R^n$. Let $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$. Choose either $J=[a,a+T]$ or $J=[a-T,a]$, and suppose $Q=J\times B\subseteq U$. For $f:U\to\mathbb R^n$ continuous on $Q$, put

$$
M=\max_{(t,y)\in Q}\|f(t,y)\|,\qquad b=\min\{T,r/M\},
$$

where $b=T$ when $M=0$. Use $I=[a,a+b]$ for the forward choice of $J$ and $I=[a-b,a]$ for the backward choice.

There is a solution $x:I\to B$ satisfying $x(a)=z$ and $x'(t)=f(t,x(t))$ for all $t\in I$, with one-sided derivatives at its endpoints.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md) — the closed Euclidean ball.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Subsequential convergence of Euler polygons](subsequential-convergence-of-euler-polygons.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, Theorem 2.19, p. 56, with the cylinder parameters in (2.71), p. 55; §2.2, (2.10), p. 36, and (2.16) with its zero-bound convention, p. 37.

## Related topics

- [Cauchy–Peano existence theorem](../../../cauchy-peano-exists.md) — the local theorem for a field continuous on the whole space.
