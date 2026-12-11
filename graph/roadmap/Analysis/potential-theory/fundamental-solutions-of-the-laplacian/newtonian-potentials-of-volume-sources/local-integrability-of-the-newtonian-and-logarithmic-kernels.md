# Local integrability of the Newtonian and logarithmic kernels

For $n\ge1$, write $s_{n-1}$ for the surface area of the unit sphere in $\mathbb R^n$. For $z\ne0$ put

$$
\Phi_n(z)=\begin{cases}
|z|^{2-n}/((n-2)s_{n-1}), &n\ne2,\\
-\log|z|/(2\pi), &n=2.
\end{cases}
$$

For each pole $x$, the translate $y\mapsto\Phi_n(x-y)$ is locally integrable: its absolute value has finite integral on every compact set. The unnormalized radial integrals over a ball of radius $0<\varepsilon<1$ are

$$
\int_{|z|\le\varepsilon}|z|^{2-n}\,dz=s_{n-1}\frac{\varepsilon^2}{2}\quad(n\ne2),
\qquad
\int_{|z|\le\varepsilon}\log|z|\,dz=\pi\varepsilon^2(\log\varepsilon-\tfrac12)\quad(n=2).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): take the boundary of the unit ball.
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): local integrability means $L^1$ on compact sets.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)
- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the radial power integral reduces to integrating $r$.

## Expansion

Attach the polar integration formula and the evaluation of the logarithmic radial integral used in Driver’s proof of Theorem 43.5, pp. 899–900.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=125), UC San Diego lecture notes, June 9, 2003, Chapter 43, Notation 43.3, (43.4)–(43.5), p. 898; proof of Theorem 43.5, the two small-ball integrals and local integrability, pp. 899–900.
