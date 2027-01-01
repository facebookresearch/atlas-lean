# Matching the branch variations at a Melnikov zero

Let $\gamma$ be a nonconstant homoclinic solution of a smooth planar field $f$ to a hyperbolic saddle $p$, and $a=\gamma(0)$ a regular point. Use the [smooth normal cuts](normal-cuts-of-the-continued-saddle-branches.md) for smooth $2\pi$-periodic forcing $\varepsilon g(s-t_0,x,\varepsilon)$ at offset $t_0\in\mathbb R/(2\pi\mathbb Z)$. Let $X^\pm(s;t_0,\varepsilon)$ be the solutions with $X^\pm(0;t_0,\varepsilon)=x^\pm(t_0,\varepsilon)$, on $s\ge0$ for the stable sign $+$ and $s\le0$ for the unstable sign $-$. Put $A(s)=Df(\gamma(s))$ and $b(s)=g(s-t_0,\gamma(s),0)$.

On each half-line $\xi^\pm(s)=\partial_\varepsilon X^\pm(s;t_0,0)$ is the unique bounded solution there of the normal boundary problem

$$
\xi'=A(s)\xi+b(s),\qquad f(a)\cdot\xi(0)=0.
$$

The boundary condition does not prescribe $\xi(0)=0$. With $M_a$ the homoclinic Melnikov integral in the phase-minus-offset convention, the following are equivalent:

- $M_a(t_0)=0$.
- $\xi^-(0)=\xi^+(0)$.
- The forced variational equation has a solution bounded on the whole real line, without any section condition.

When these hold, all bounded solutions on the line are the matched solution plus $c f(\gamma(s))$ for $c\in\mathbb R$. No simplicity of the zero is assumed.

## Depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [The variations of the cut solutions are bounded on their half-lines](bounded-variations-of-the-cut-solutions.md), for the boundedness of $\xi^\pm$
- [Bounded solutions on a half-line of the linear equation along a saddle loop](bounded-solutions-on-a-half-line-along-a-saddle-loop.md), for the uniqueness
- [Bounded solutions on the whole line of the forced equation along a saddle loop](bounded-solutions-on-the-line-along-a-saddle-loop.md), for the three equivalent conditions
- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)
- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md)
- [Fundamental theorem of calculus on a finite interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Integral of exponential decay](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-exp-decay.md)
- [Uniqueness for homogeneous linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

The boundedness of the variations, the uniqueness on each half-line and the criterion on the whole line have pages, listed above. It remains to compare the conventions with the places cited below.

## Sources

The bounded-solvability criterion is derived here. For the conventions on the two variations and the integral: [Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems* (author-hosted preliminary version, AMS GSM 140, §13.3, pp. 335–337, (13.12)–(13.17), (13.19)–(13.22))][teschl2012ode] (not read; unverified).

[teschl2012ode]: https://doi.org/10.1090/gsm/140
