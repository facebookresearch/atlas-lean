# Integral equation defect of an Euler polygon

Fix $(a,z)$ in an open set $U\subseteq\mathbb R\times\mathbb R^n$. For $r,T>0$, put $B=\{y\in\mathbb R^n:\|y-z\|\le r\}$ and suppose $Q=[a,a+T]\times B\subseteq U$. Let $f:U\to\mathbb R^n$ be continuous on $Q$. Write $M=\max_{(s,y)\in Q}\|f(s,y)\|$ and $b=\min\{T,r/M\}$, with $b=T$ if $M=0$.

Let $P_h$ be the Euler polygon starting at $(a,z)$ with step size $h>0$. There are bounds $\eta(h)\ge 0$, tending to zero as $h\downarrow 0$, for the variation of $f$ on a step: for $(s,y),(u,w)\in Q$ with $|s-u|\le h$ and $\|y-w\|\le Mh$, one has $\|f(s,y)-f(u,w)\|\le\eta(h)$. With any such bounds the error in the integral equation satisfies

$$
\left\|P_h(t)-z-\int_a^t f(s,P_h(s))\,ds\right\|
\le (t-a)\,\eta(h)\qquad (a\le t\le a+b).
$$

## Depends on

- [Euler polygon of an initial value problem](euler-polygon.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Uniform continuity of a function on a subset](../../../../../Topology/uniform-spaces/uniform-continuity-real.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Confinement and slope bound for Euler polygons](confinement-and-slope-bound-for-euler-polygons.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Frozen-field integral representation of an Euler polygon](frozen-field-integral-representation-of-an-euler-polygon.md)

## Expansion


The [frozen-field integral representation](frozen-field-integral-representation-of-an-euler-polygon.md) supplies the left-mesh-point formula in Teschl, §2.7, (2.74), p. 56. Attach the compactness-to-uniform-continuity step for $f$ on $Q$ that gives the vanishing step bounds in (2.73). Together with confinement and the slope bound, these bounds control the integrand in (2.75).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, (2.71)–(2.75), pp. 55–56; §2.2, (2.16) and the convention following it, p. 37.
