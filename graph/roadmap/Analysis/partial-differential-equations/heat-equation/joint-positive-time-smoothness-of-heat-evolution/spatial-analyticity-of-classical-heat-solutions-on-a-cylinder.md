# Spatial analyticity of a classical heat solution on a bounded cylinder

Let $T>0$ and let $\Omega\subset\mathbb R^n$ be a bounded domain whose closure is a $C^2$ submanifold with $C^2$ boundary. Suppose $u$ is a classical solution of $\partial_t u=\tfrac12\Delta_x u$ on $[0,T]\times\overline\Omega$ of class $C^{2,1}$: $u$, its spatial derivatives through order two and its first time derivative are continuous up to the boundary. Here $\Delta_x u=\sum_{j=1}^n\partial_{x_j}^2u$.

For each fixed $t\in(0,T)$, $x\mapsto u(t,x)$ is real analytic in $\Omega$: around every $x\in\Omega$ the spatial slice is represented by a convergent power series in the spatial coordinates.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Space-time cylinder](../../weak-solutions-of-parabolic-equations/cylinder.md): the time coordinate is written first.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md): use boundary regularity of order two.
- [The class `C^{2,1}(Ω̄ × (0, ∞))`](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-c21.md): restrict the time interval to $[0,T]$; for complex values take real and imaginary parts.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the Euclidean spatial Laplacian.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): for positive time the Gaussian depends analytically on the spatial variable through its quadratic exponent.

## Expansion

Attach the local analytic control of the heat-kernel integrals in the bounded-cylinder representation needed to pass spatial analyticity to $u(t,\cdot)$ in Driver’s Remark 45.12 (§45.2, pp. 955–957).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=178), UC San Diego lecture notes, June 9, 2003, §45.2, hypotheses on the cylinder and classical solution, printed p. 955; homogeneous equation in Corollary 45.11, p. 956; Remark 45.12, p. 957 (analyticity in the spatial variable).

## Related topics

- [Interior smoothness of a classical heat solution on a bounded cylinder](interior-smoothness-of-classical-heat-solutions-on-a-cylinder.md)
