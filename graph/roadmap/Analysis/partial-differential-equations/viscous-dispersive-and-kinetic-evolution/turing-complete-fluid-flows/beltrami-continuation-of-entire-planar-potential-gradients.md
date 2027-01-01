# Beltrami continuation of entire planar potential gradients

Call a real function on $\mathbb R^n$ *entire* if it extends holomorphically to all of
$\mathbb C^n$. Use the Euclidean metric and the standard orientation, so the first
component of $\operatorname{curl}u$ is $\partial_y u_3-\partial_z u_2$.

Let $F:\mathbb R^2\to\mathbb R$ be entire and let $\lambda$ be a nonzero real constant.
There is a unique smooth vector field $u:\mathbb R^3\to\mathbb R^3$ satisfying

$$
\begin{aligned}
\operatorname{curl}u&=\lambda u &&\text{on }\mathbb R^3,\\
u(x,y,0)&=(\partial_x F(x,y),\partial_y F(x,y),0)
&&\text{for all }(x,y)\in\mathbb R^2.
\end{aligned}
$$

Each component of this field extends holomorphically to all of $\mathbb C^3$.
Uniqueness holds among all smooth real fields, without assuming such an extension.

## Depends on

- [Euclidean space](../../../function-spaces/sobolev-embedding-theorem/e.md) and [smooth vector fields](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Fréchet differentiability at a point](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) over $\mathbb C$
- [Gradient of a scalar function](../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md) and [coordinate partial derivatives](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Curl from coordinate derivatives](../../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md) for time-independent fields

## Proof depends on

- [Entire scalar Helmholtz propagation from a plane](entire-scalar-helmholtz-propagation-from-a-plane.md)
- [Holomorphy of complex coordinate derivatives](../../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/holomorphy-of-complex-coordinate-derivatives.md) and [the holomorphic Jacobian on the real coordinate slice](../../../complex-analysis/several-complex-variables/regularity-of-holomorphic-functions-of-several-v/the-holomorphic-jacobian-on-the-real-coordinate-slice.md)
- [Holomorphic maps of several complex variables are analytic](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md)
- [Divergence in coordinates](../../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md) and [symmetry of mixed partial derivatives](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Analyticity of smooth homogeneous solutions](../../elliptic-equations/analytic-regularity-for-elliptic-operators/analyticity-of-smooth-homogeneous-solutions.md) for the [elliptic operator](../../elliptic-equations/analytic-regularity-for-elliptic-operators/ellipticity-of-a-scalar-differential-operator.md) $\partial_x^2+\partial_y^2+\partial_z^2+\lambda^2$ on $\mathbb R^3$
- [Real-analytic functions on open subsets of $\mathbb R^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md) and the [identity principle on a connected set](../../../complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/identity-principle-for-analytic-functions.md)

## Remarks

The source's claims beyond the statement above.

An analytic tangential trace $(v_1(x,y),v_2(x,y),0)$ on $z=0$ for the curl equation
must satisfy $\partial_y v_1=\partial_x v_2$ throughout the plane. See Cardona, Miranda
and Peralta-Salas, Section 3, equation (5) and its planar form (not read; unverified).

## Sources

- Robert Cardona, Eva Miranda and Daniel Peralta-Salas, "Computability and Beltrami fields in Euclidean space", *Journal de Mathématiques Pures et Appliquées* 169, 2023, pp. 50–81, <https://doi.org/10.1016/j.matpur.2022.11.007>; arXiv:2111.03559v3, Section 3, pp. 8–10, equation (5) and its planar form, Theorem 9 and its proof, in particular equations (6)–(8) (not read; unverified).
