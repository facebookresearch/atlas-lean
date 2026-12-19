# Global Cauchy–Kovalevskaya theorem for curl with entire planar data

Call a function on $\mathbb R^n$ *entire* if it extends to a holomorphic function on all of $\mathbb C^n$. For a vector field this condition applies to each component.

On the plane $z=0$, an analytic tangential datum $(v_1(x,y),v_2(x,y),0)$ for the curl equation must satisfy $\partial_y v_1=\partial_x v_2$ everywhere. The theorem prescribes the two tangential components as the gradient of an entire potential.

Let $F:\mathbb R^2\to\mathbb R$ be entire and let $\lambda$ be any nonzero real constant. There is a unique smooth vector field $u:\mathbb R^3\to\mathbb R^3$ satisfying

$$
\operatorname{curl} u=\lambda u \quad\text{on }\mathbb R^3,
\qquad u(x,y,0)=(\partial_x F(x,y),\partial_y F(x,y),0)
\quad\text{for all }(x,y)\in\mathbb R^2.
$$

This field is entire. The gradient and curl use the Euclidean metric and the standard orientation.

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Real-analytic functions on open subsets of $\mathbb R^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md)
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) over $\mathbb C$
- [Smooth vector fields](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Gradient of a scalar function](../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Curl from coordinate derivatives](../../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md) for time-independent fields

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Analytic elliptic regularity](../../elliptic-equations/analytic-regularity-for-elliptic-operators/distributional-regularity-and-invariant-operators.md)
- [Identity principle for analytic functions on a connected set](../../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Expansion

Add pages for local uniqueness with compatible analytic Beltrami data and for the global scalar Helmholtz Cauchy problem with entire value and normal derivative on a plane.

## Sources

- Robert Cardona, Eva Miranda and Daniel Peralta-Salas, "Computability and Beltrami fields in Euclidean space", *Journal de Mathématiques Pures et Appliquées* 169, 2023, pp. 50–81, <https://doi.org/10.1016/j.matpur.2022.11.007>; read as arXiv:2111.03559v3: Section 3, pp. 8–10, equation (5) and its planar form, Theorem 9 and its proof, in particular equations (6)–(8).
