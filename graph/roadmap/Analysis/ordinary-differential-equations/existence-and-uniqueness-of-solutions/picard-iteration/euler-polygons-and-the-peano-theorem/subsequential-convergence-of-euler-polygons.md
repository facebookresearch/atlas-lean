# Subsequential convergence of Euler polygons

Fix $(a,z)$ in an open set $U\subseteq\mathbb R\times\mathbb R^n$. For $r,T>0$, put $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and suppose $Q=[a,a+T]\times B\subseteq U$. Let $f:U\to\mathbb R^n$ be continuous on $Q$. Write $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$, with $b=T$ if $M=0$.

For any sequence of positive step sizes $h_j\downarrow 0$, consider the Euler polygons $P_{h_j}$ from $(a,z)$ on $I=[a,a+b]$. Some subsequence converges uniformly on $I$. Every such uniform limit $x$ takes its values in $B$ and satisfies

$$
x(t)=z+\int_a^t f(s,x(s))\,ds\qquad(t\in I).
$$

In particular, $x(a)=z$ and $x'(t)=f(t,x(t))$ on $I$, with the derivative taken from within the interval at its endpoints.

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence on the time interval.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Confinement and slope bound for Euler polygons](confinement-and-slope-bound-for-euler-polygons.md)
- [A family of functions with a common Lipschitz constant is uniformly equicontinuous](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/lipschitz-family-is-uniformly-equicontinuous.md)
- [Arzelà–Ascoli for curves on a compact interval](arzela-ascoli-for-curves-on-a-compact-interval.md)
- [Integral equation defect of an Euler polygon](integral-equation-defect-of-an-euler-polygon.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Interval integrals under uniform convergence](interval-integrals-under-uniform-convergence.md)
- [Derivative of a Picard iterate on a closed interval](derivative-of-a-picard-iterate.md)
- [The integral equation for an ODE solution](integral-equation-for-an-ode-solution.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, paragraph following (2.72) and (2.73)–(2.76), pp. 55–56; §2.2, (2.10)–(2.11), p. 36; §2.2, (2.16) and the convention following it, p. 37.
