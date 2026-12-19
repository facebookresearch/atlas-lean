# Equal tangent-type dimensions can vary in higher real codimension

Let $M\subset\mathbb C^n$ be a smooth real submanifold with $\dim_{\mathbb R}M<2n-1$. At $p\in M$, intersect its complexified real tangent space $T_pM\otimes_{\mathbb R}\mathbb C$ with the ambient spans of the $\partial/\partial z_j$ and the $\partial/\partial\bar z_j$, respectively. Denote these intersections by $T_p^{1,0}M$ and $T_p^{0,1}M$. At each point,

$$\dim_{\mathbb C}T_p^{1,0}M=\dim_{\mathbb C}T_p^{0,1}M.$$

The common dimension need not be constant as $p$ ranges over $M$. This differs from a smooth real hypersurface in $\mathbb C^n$, for which both dimensions are $n-1$ at every point.

## Depends on

- [Differential of a smooth map at a point, acting on derivations](../../../../Geometry/differential-geometry/differentiable-manifolds/tangent-spaces-and-point-derivations/differential-smooth-map.md): use the inclusion of the real submanifold to regard its tangent as a real subspace of the ambient tangent; then extend scalars to the complex numbers.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the barred coordinate directions are defined from the underlying real directions; conjugation in that real basis exchanges barred and unbarred directions.

## Proof depends on

- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md): conjugation fixes the complexified real tangent setwise and exchanges the two ambient type spaces. The conjugates of a basis of one intersection form a basis of the other: conjugating a linear relation conjugates its coefficients, and conjugating twice recovers every vector.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): for a hypersurface, a real local defining function has nonzero differential. Its restrictions to the two ambient types are conjugate nonzero functionals, so each kernel has complex dimension $n-1$.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for an independent check of nonconstancy, use the graph parametrization $z\mapsto(z,z\bar z)$ in $\mathbb C^2$. Projection to the first coordinate is its smooth inverse on the image, so this is a connected smooth real surface of codimension two. Its complexified tangent annihilates both $w-z\bar z$ and $\bar w-z\bar z$; their differentials are independent in the $w,\bar w$ coordinates, so these two equations cut out the whole complexified tangent.
- [Leibniz rule for Wirtinger derivatives](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): for a type $(0,1)$ vector $a\,\partial_{\bar z}+b\,\partial_{\bar w}$ the two tangent equations are $-za=0$ and $b-za=0$. At $z=0$ this leaves $a$ free and $b=0$; at $z\ne0$ it forces $a=b=0$. Thus the dimensions are one and zero at different points of the same surface. Conjugation gives the same counts for type $(1,0)$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=66), v4.5 (December 9, 2026), §2.3, Remark 2.3.4, printed p. 66 (equality and possible variation in higher real codimension). For the type-space intersections see [pp. 62–64](https://www.jirka.org/scv/scv.pdf#page=64); for the hypersurface comparison see Proposition 2.3.3, pp. 65–66. The remark states the possible variation without giving an example.
