# Which pairs of radii determine a harmonic function on a disk?

Let $u$ be a real harmonic function on the open disk $|z|<R$ in the plane, and fix $0<\alpha\le\pi$. On each of the rays with arguments $0$ and $\alpha$, sample $u$ at any sequence of distinct radii in $(0,R)$ tending to zero. The two sequences need not be the same. These data determine $u$ on the disk if and only if $\alpha/\pi$ is irrational.

More precisely, in polar coordinates $z=re^{i\theta}$, write the homogeneous term of degree $n\ge1$ in the Taylor expansion at the center as

$$
 r^n\big(a_n\cos(n\theta)+b_n\sin(n\theta)\big).
$$

For $n\ge0$ let $d_n$ and $e_n$ be the coefficients of $r^n$ in the Taylor series at $r=0$ of the two radial restrictions $r\mapsto u(r)$ and $r\mapsto u(re^{i\alpha})$. The samples determine both series. The constant terms are $d_0=e_0=u(0)$. For every $n\ge1$, $a_n=d_n$; if moreover $\sin(n\alpha)\ne0$, then

$$
 b_n=\frac{e_n-d_n\cos(n\alpha)}{\sin(n\alpha)}.
$$

When $\alpha/\pi=p/q$ in lowest terms, the kernel of the linear map sending $u$ to its two sample sequences consists exactly of the harmonic functions on the disk whose Taylor series at zero has zero constant term and contains only terms $b_{jq}r^{jq}\sin(jq\theta)$ for $j\ge1$; in particular this kernel does not depend on the chosen sequences. Also $\operatorname{Im}(z^q)$ is a nonzero harmonic function that vanishes on both rays.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonic means twice continuously differentiable with vanishing Laplacian in the open disk; no boundary trace at radius $R$ is required.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](real-analytic-function.md): it supplies the Taylor expansion at the center, whose homogeneous terms the statement uses.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../exists-differentiable-on-re-eq-of-harmon.md)
- [Harmonic functions are real-analytic](harmonic-functions-are-real-analytic.md)
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](harmonic-functions-with-equal-derivatives-at-a-point-coincide.md)

## Expansion

A good expansion links:

- a page stating that the homogeneous terms of the Taylor expansion at the center of a harmonic function on the disk are unique and equal $\operatorname{Re}(c_nz^n)$, where $f=\sum_nc_nz^n$ is holomorphic with real part $u$;
- a page stating that the radial restriction $t\mapsto u(te^{i\beta})$ has Taylor coefficients $u(0)$ and $a_n\cos(n\beta)+b_n\sin(n\beta)$ for $n\ge1$;
- a page stating that a real power series converging on $(-R,R)$ and vanishing along a sequence of positive points tending to $0$ has all coefficients zero;
- a page stating that a harmonic function on the disk whose expansion has only terms $r^{jq}\sin(jq\theta)$ vanishes on the rays with arguments $0$ and $p\pi/q$;
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md);
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](real-analytic-function.md);
- [Harmonic functions on simply connected domains are real parts](../exists-differentiable-on-re-eq-of-harmon.md);
- [Harmonic functions are real-analytic](harmonic-functions-are-real-analytic.md);
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](harmonic-functions-with-equal-derivatives-at-a-point-coincide.md);
- [The Taylor series of a holomorphic map converges to it](../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/has-fpower-series-on-ball-of-differentia.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.6)–(6.4.10), printed p. 227, for the angular modes $\cos(n\theta)$ and $\sin(n\theta)$.

- L. Flatto, D. J. Newman and H. S. Shapiro, *The level curves of harmonic functions*, Trans. Amer. Math. Soc. 123 (1966), 425–436, §III.1, pp. 425–426. For entire planar harmonic functions their reflection argument gives uniqueness on two lines at an irrational multiple of pi, while rational angles admit nonzero examples. The disk-centred, sequence-sampled version, its coefficient recovery and its exact kernel are derived here.
