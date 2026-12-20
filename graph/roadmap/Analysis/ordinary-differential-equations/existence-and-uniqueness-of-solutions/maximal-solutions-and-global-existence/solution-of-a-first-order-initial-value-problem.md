# Classical solution of a first-order initial value problem

Let $U\subseteq\mathbb R\times\mathbb R^n$ be open, let $f:U\to\mathbb R^n$ be continuous, and fix $(t_0,x_0)\in U$. On an open interval $I$ containing $t_0$, a **solution** of the initial value problem $x'=f(t,x)$, $x(t_0)=x_0$, is a continuously differentiable map $u:I\to\mathbb R^n$ with $u(t_0)=x_0$ such that, for every $t\in I$,

$$
(t,u(t))\in U \qquad\text{and}\qquad u'(t)=f(t,u(t)).
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012. In the author's preliminary version: §1.2, (1.14) and (1.16), pp. 6–7 (classical solutions and systems); §2.2, (2.10), p. 36 (first-order initial data and domain); §2.6, pp. 50–51 (solutions on open intervals).
