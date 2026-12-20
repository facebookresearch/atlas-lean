# Radial profiles of harmonic functions away from the origin

Let $n\ge 2$ and suppose $u(x)=F(|x|)$ is harmonic on $\mathbb R^n\setminus\{0\}$. There are real constants $a,b$ such that, for every $r>0$,

$$
F(r)=
\begin{cases}
a\log r+b, & n=2,\\[2pt]
a/r^{n-2}+b, & n\ge 3.
\end{cases}
$$

Here harmonic means that $u$ is $C^2$ and $\Delta u=0$ on the punctured space.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Radial functions on $\mathbb{R}^n$](../../function-spaces/radial-sobolev-embedding/is-radial.md)
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrates the known derivative on a compact interval inside the positive axis.
- [Product rule for the diffusion term](../../ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/deriv-mul-deriv.md): take $D(r)=r^{n-1}$ and $v=F$ in the one-variable product rule.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a vanishing derivative makes $r^{n-1}F'(r)$ constant on positive radii.
- [Euclidean Laplacian in terms of the radial profile](laplacian-in-terms-of-the-radial-profile.md)
- [Integral affine reciprocal](../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md): integration of $1/r$ on positive radii.
- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110), Aalto University, 2025, §4.4, printed pp. 107–108: the radial equation for $r>0$ and its two families of solutions immediately before Definition 4.16. See also [Definition 4.1](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100), printed p. 97, for harmonicity.
- The power-law characterization for $n\ne 2$ is also posed as an exercise in Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=274), University of Toronto, APM346 (7 June 2021 snapshot, 2026 title page), Problems to Chapter 7, Problem 1(d), printed p. 264.

## Related topics

- [The Newtonian kernel is harmonic away from the origin](harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [The logarithm of the norm is harmonic on the punctured plane](harmonic-on-nhd-log-norm-euclidean-space.md)
