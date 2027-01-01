# A weakly robust Turing complete gradient field on the plane

There are smooth functions $f:\mathbb R^2\to\mathbb R$ and $\varepsilon:\mathbb R^2\to(0,1)$, with $\varepsilon(p)\to 0$ as $\|p\|\to\infty$, such that the Euclidean gradient $\nabla f$ is [Turing complete](turing-complete-vector-fields.md) and so is every smooth vector field $Y:\mathbb R^2\to\mathbb R^2$ satisfying

$$
\|Y(p)-\nabla f(p)\|\leq\varepsilon(p)\qquad\text{for every }p\in\mathbb R^2.
$$

The same tolerance works for all machines, input tapes and prescribed finite output strings. It bounds the Euclidean norm of the perturbation pointwise, not its derivatives. The field $Y$ need not be a gradient.

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) of order $\infty$
- [Gradient of a scalar function](../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Smooth vector fields](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Turing complete vector fields](turing-complete-vector-fields.md)

## Proof depends on

- [A smooth cutoff that rises from zero to one](../../../calculus-in-normed-spaces/smooth-maps/smooth-transition-functions/a-cutoff-that-rises-from-zero-to-one.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Generalized Gronwall inequality](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md)

## Expansion

Add pages for the smooth curves encoding computation histories (Lemma 12), the transverse contraction estimate (Proposition 15) and the confinement of perturbed trajectories to the encoding bands (Proposition 18).

## Sources

- Robert Cardona, Eva Miranda and Daniel Peralta-Salas, "Computability and Beltrami fields in Euclidean space", *Journal de Mathématiques Pures et Appliquées* 169, 2023, pp. 50–81, <https://doi.org/10.1016/j.matpur.2022.11.007>; read as arXiv:2111.03559v3: Section 2, Definition 7 and the interval encoding in Section 2.2; Section 4, equation (10) and Theorem 10 (pp. 10–11), Lemma 12, Propositions 15 and 18, and Theorem 20 with its proof (pp. 23–24).
