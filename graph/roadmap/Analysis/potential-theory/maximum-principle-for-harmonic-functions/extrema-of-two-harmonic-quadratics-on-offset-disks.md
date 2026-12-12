# Extrema of two harmonic quadratics on offset unit disks

Let $D_a=\{(x,y):(x-a)^2+y^2\le1\}$ for $a=1$ or $a=2$. The harmonic polynomials $u(x,y)=xy$ and $w(x,y)=x^2-y^2$ have the following extrema on these closed disks.

- For $u$, put $c_1=1/2$, $c_2=(\sqrt3-1)/2$ and $h_a=\sqrt{1-c_a^2}$. The maximum on $D_a$ is $(a+c_a)h_a$, attained only at $(a+c_a,h_a)$. The minimum is its negative, attained only at $(a+c_a,-h_a)$.
- On $D_1$, $w$ has maximum $4$ only at $(2,0)$ and minimum $-1/2$ exactly at $(1/2,\sqrt3/2)$ and $(1/2,-\sqrt3/2)$.
- On $D_2$, $w$ has maximum $9$ only at $(3,0)$ and minimum $1$ only at $(1,0)$.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): in the plane, harmonicity of a twice differentiable polynomial means that its two pure second derivatives sum to zero. Both derivatives are zero for $u$; for $w$ they are $2$ and $-2$.

## Proof depends on

- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): each disk is nonempty and compact, so each polynomial and its negative attain their maxima.
- [Strong maximum principle for planar harmonic functions](eq-on-of-is-max-on-complex.md): neither polynomial is constant on the open disk. Applying the strong maximum principle to each sign puts every extremum on the circle. Write a boundary point as $(a+t,\pm\sqrt{1-t^2})$ with $-1\le t\le1$.
- [Fermat's theorem at a local minimum](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md): on the upper semicircle $u=(a+t)\sqrt{1-t^2}$ is positive in the interior of the parameter interval and zero at its ends. Its derivative vanishes precisely when $2t^2+at-1=0$. The unique interior root is $c_a$ (the other is $-1$ for $a=1$ and less than $-1$ for $a=2$). Reflection across the horizontal axis gives every minimizer. On either semicircle $w=2(t+a/2)^2+a^2/2-1$. Its minimum occurs only at $t=-a/2$; this labels two points for $a=1$ but just one for $a=2$. Its maximum occurs only at the endpoint $t=1$, the point farthest from $-a/2$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=277), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 7, Problems 14–17, printed pp. 267–268. Determining the extrema and every point of attainment for these particular functions and disks is posed as an exercise in each problem. For reduction to the boundary see §7.2.5, Theorem 7.2.5(i)–(ii), p. 257.
