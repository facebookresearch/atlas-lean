# First derivatives of a Newtonian volume potential

Let $n\ge 3$ be an integer, let $\Omega\subseteq\mathbb R^n$ be bounded and open, and let $f\in L^\infty(\Omega)$ be real-valued with respect to Lebesgue measure. Write $v_n$ for the volume of the Euclidean unit ball and set $G(z)=|z|^{2-n}/[n(2-n)v_n]$ for $z\ne 0$. For $x\in\mathbb R^n$, define $w(x)=\int_\Omega G(x-y)f(y)\,dy$, where $dy$ is Lebesgue volume. Then $w$ is continuously differentiable on $\mathbb R^n$ and, for every $x\in\mathbb R^n$ and $1\le i\le n$,

$$
\partial_i w(x)=\int_\Omega(\partial_i G)(x-y)f(y)\,dy.
$$

Both volume integrals converge absolutely. The derivative of $G$ acts on its argument, and the integrands may be assigned any value at $y=x$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)

## Sources

- J. Hulshof, *Elliptic and Parabolic Equations*, Vrije Universiteit Amsterdam lecture notes (PDF compiled 7 October 2007), §3, [Theorem 3.1 and proof, pp. 16–17](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=16).
