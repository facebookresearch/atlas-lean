# Interior smoothness of a classical heat solution on a bounded cylinder

Let $T>0$ and let $\Omega\subset\mathbb R^n$ be a bounded domain whose closure is a $C^2$ submanifold with $C^2$ boundary. Suppose $u$ is a classical solution of $\partial_t u=\tfrac12\Delta_x u$ on $[0,T]\times\overline\Omega$ of class $C^{2,1}$: $u$, its spatial derivatives through order two and its first time derivative are continuous up to the boundary. Here $\Delta_x u=\sum_{j=1}^n\partial_{x_j}^2u$.

Then $u\in C^\infty((0,T)\times\Omega)$, jointly in the time and space variables.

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

- [Smoothness of the zero-extended heat kernel away from its pole](zero-extension-of-the-gaussian-heat-kernel-away-from-the-pole.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): an interior point is separated from the lateral boundary.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach Driver’s bounded-cylinder representation (45.6) and the local bounds for differentiating its integrals repeatedly at interior points (§45.2, Theorem 45.10, p. 955, and the proof of Corollary 45.11, p. 957).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=178), UC San Diego lecture notes, June 9, 2003, §45.2, hypotheses on the cylinder and classical solution, printed p. 955; Corollary 45.11, p. 956, and proof, p. 957.

## Related topics

- [The heat convolution is smooth at positive time](../heat-convolution-smooth.md): smoothness for a whole-space convolution of bounded data rather than an arbitrary solution on the cylinder.
