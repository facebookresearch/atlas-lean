# Limits of logistic iterates for $1<r\le 3$

Fix $1<r\le 3$. Start at any $x_0\in[0,1]$ and iterate $x_{n+1}=r x_n(1-x_n)$. The limit is determined by whether the starting point is an endpoint:

$$
\lim_{n\to\infty}x_n=
\begin{cases}
0, & x_0\in\{0,1\},\\
1-1/r, & 0<x_0<1.
\end{cases}
$$

## Depends on

- [Logistic Map](logistic-map.md)
- [Forward orbit](../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)
- [Fixed points and multipliers of the logistic map](fixed-points.md)
- [Convergence of logistic iterates with one-step ratios in $(-1,1)$](convergence-from-one-step-ratios.md)
- [Points in $[2/r,1]$ are mapped below the positive fixed point](upper-interval-maps-below-fixed-point.md)
- [Orbits below the positive fixed point reach $[1/r,p]$](lower-orbits-reach-reciprocal-interval.md)
- [Convergence of logistic iterates starting in $(1/r,p)$](convergence-from-reciprocal-interval.md)

## Proof depends on

- [One-step error at the positive logistic fixed point](one-step-error-at-the-positive-fixed-point.md)
- [Two-step error at the positive logistic fixed point](two-step-error-at-the-positive-fixed-point.md)
- [Convergence of logistic iterates with one-step ratios in $(-1,1)$](convergence-from-one-step-ratios.md)
- [Points in $[2/r,1]$ are mapped below the positive fixed point](upper-interval-maps-below-fixed-point.md)
- [Orbits below the positive fixed point reach $[1/r,p]$](lower-orbits-reach-reciprocal-interval.md)
- [Convergence of logistic iterates starting in $(1/r,p)$](convergence-from-reciprocal-interval.md)

## Expansion

- [Convergence of logistic iterates with one-step ratios in $(-1,1)$](convergence-from-one-step-ratios.md)
- [Points in $[2/r,1]$ are mapped below the positive fixed point](upper-interval-maps-below-fixed-point.md)
- [Orbits below the positive fixed point reach $[1/r,p]$](lower-orbits-reach-reciprocal-interval.md)
- [Convergence of logistic iterates starting in $(1/r,p)$](convergence-from-reciprocal-interval.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=303), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.1, pp. 292–293, the two stable sets specified just before (11.3) and the argument ending after (11.4); §10.2, (10.16) on p. 282 and the stable-set definition on p. 283.
