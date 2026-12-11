# A pointwise Laplacian test from small-sphere averages

Let $n\ge1$, $\Omega\subseteq\mathbb R^n$ be open, $u\in C^2(\Omega;\mathbb R)$, and $x\in\Omega$. Suppose that for every sufficiently small $r>0$ the average over the sphere centered at $x$ satisfies

$$
u(x)\le \frac{1}{\sigma_r(\partial B(x,r))}
          \int_{\partial B(x,r)}u(y)\,d\sigma_r(y),
$$

where $B(x,r)=\{y:|y-x|<r\}$ and $\sigma_r$ is surface measure on its boundary. Then $\Delta u(x)=\sum_{j=1}^n\partial_j^2u(x)\ge0$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): on the boundary of the radius-$r$ ball.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): here the metric is Euclidean and the Laplacian is the sum of the coordinate second derivatives.

## Proof depends on

- [Second radius derivative of a spherical mean](second-radius-derivative-of-a-spherical-mean.md)
- [The second derivative is nonnegative at a local minimum](../../../real-functions/multivariable-calculus/hessian-matrix/deriv-deriv-nonneg.md)

## Expansion

Attach the translation and radius-scaling change of variables from the normalized surface integral on $\partial B(x,r)$ to the unit-sphere integral in Driver’s first proof of Proposition 43.14, p. 906.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=127), UC San Diego lecture notes, June 9, 2003, §43.1, Proposition 43.14, second assertion, (43.23), printed p. 905, and first proof, (43.24)–(43.25), pp. 906–907.

## Related topics

- [Subharmonic functions with second partial derivatives have nonnegative Laplacian](../../../potential-theory/subharmonic-functions/saks184-subharmonic-laplacian-nonneg.md): the planar theorem assumes subharmonicity on the whole plane and existence, but not continuity, of the pure second partials.
