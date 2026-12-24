# Virtual work in a constraint chart

Let $g:\mathbb R^n\to\mathbb R^m$ be $C^3$, with Jacobian of rank $m$ at every point of $\mathcal M=g^{-1}(0)$. Let $\Phi:U\to\mathcal M$ be the inverse of a local $C^3$ chart, where $U$ is open in $\mathbb R^{n-m}$. At $u\in U$ write $q=\Phi(u)$, $P=D\Phi(u)$ and $G=Dg(q)$. Identify $T_q\mathcal M$ with its image in $\mathbb R^n$ under the derivative of the inclusion.

The admissible virtual displacements at $q$ are the vectors $P w$ for $w\in\mathbb R^{n-m}$. They fill the tangent space, and their orthogonal complement consists of the constraint forces:

$$
\operatorname{im}P=T_q\mathcal M=\ker G,\qquad
(\operatorname{im}P)^\perp=\operatorname{im}G^{\mathsf T}.
$$

In other words, a force $r\in\mathbb R^n$ does zero work on every such displacement, $P^{\mathsf T}r=0$, exactly when $r=G^{\mathsf T}\lambda$ for some $\lambda\in\mathbb R^m$.

## Depends on

- [Position, velocity and acceleration constraints](holonomic-constraint-levels.md)
- [Charts on a regular level set](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/charted-space.md)
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [Derivative of a map between manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

- [Regular level sets are manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/is-manifold.md)
- [Differentiability of the inclusion of a regular level set](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/cont-mdiff-val.md)
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Sources

- S. Leyendecker, [*Mechanical integrators for constrained dynamical systems in flexible multibody dynamics*](https://www.ltd.tf.fau.de/files/2020/06/diss_sl.pdf), doctoral dissertation, Technische Universität Kaiserslautern, 2006, §2.3.4, pp. 27–28, (2.3.18)–(2.3.19) and (2.3.22), and §2.3.5, p. 29, (2.3.26) and Remark 2.3.10.
- S. Leyendecker, S. Ober-Blöbaum, J. E. Marsden and M. Ortiz, [*Discrete mechanics and optimal control for constrained systems*](https://authors.library.caltech.edu/records/w035t-37v48/files/LeObMaOr2009.pdf), Optimal Control Applications and Methods, online edition (2009), §2, PDF pp. 3–4, (2)–(4) and the discussion of the null space matrix and local parametrization between (3) and (4).
