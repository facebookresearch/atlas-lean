# Extrema of two harmonic quadratics on offset unit disks

Let $D_a=\{(x,y):(x-a)^2+y^2\le1\}$ for $a=1$ or $a=2$. The harmonic polynomials $u(x,y)=xy$ and $w(x,y)=x^2-y^2$ have the following extrema on these closed disks.

- For $u$, put $c_1=1/2$, $c_2=(\sqrt3-1)/2$ and $h_a=\sqrt{1-c_a^2}$. The maximum on $D_a$ is $(a+c_a)h_a$, attained only at $(a+c_a,h_a)$. The minimum is its negative, attained only at $(a+c_a,-h_a)$.
- On $D_1$, $w$ has maximum $4$ only at $(2,0)$ and minimum $-1/2$ exactly at $(1/2,\sqrt3/2)$ and $(1/2,-\sqrt3/2)$.
- On $D_2$, $w$ has maximum $9$ only at $(3,0)$ and minimum $1$ only at $(1,0)$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Strong maximum principle for planar harmonic functions](eq-on-of-is-max-on-complex.md)
- [Fermat's theorem at a local maximum](../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)

## Expansion

A good expansion links:

- The extrema of a harmonic function over a closed disk that is nonconstant on it are attained only on the boundary circle.
- Parametrization of the circle $(x-a)^2+y^2=1$ by $(a+t,\pm\sqrt{1-t^2})$, $t\in[-1,1]$.
- The unique maximizer of $(a+t)\sqrt{1-t^2}$ on $[-1,1]$, the root $c_a$ of $2t^2+at-1=0$ in $(-1,1)$.
- The restriction of $x^2-y^2$ to the circle as a quadratic in $t$, with its maximum at $t=1$ and its minimum at $t=-a/2$.
- Symmetry of $D_a$ under $(x,y)\mapsto(x,-y)$, which changes the sign of $xy$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=277), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 7, Problems 14–17, printed pp. 267–268, for the two functions and the two disks; these problems ask for the extrema but print no answer. The main result is derived here.
