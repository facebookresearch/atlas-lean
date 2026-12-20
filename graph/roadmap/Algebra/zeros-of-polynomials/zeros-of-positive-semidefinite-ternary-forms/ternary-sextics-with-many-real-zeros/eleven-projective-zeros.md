# Eleven real projective zeros of a nonnegative ternary sextic

Let $p\in\mathbb R[x,y,z]$ be homogeneous of degree six and nonnegative on $\mathbb R^3$. Write $Z$ for the set of $[a:b:c]\in\mathbb{RP}^2$ such that $p(a,b,c)=0$. If $Z$ contains at least eleven distinct points, then $Z$ is infinite and there exist real homogeneous cubic forms $u,v,w\in\mathbb R[x,y,z]$ satisfying the polynomial identity

$$
p=u^2+v^2+w^2.
$$

The eleven points are counted without multiplicity. Nonzero vectors that differ by a nonzero real scalar represent just one point; the origin does not represent a point.

## Depends on

- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md) defines the zero set on projective points; homogeneity makes vanishing independent of the representative.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md) is used in the real polynomial ring, with cubic forms as the polynomials being squared.

## Proof depends on

- Theorem 3.5 (pp. 6–7), with its threshold $\alpha(6)=10$, gives both infinitude of $Z$ and a factorization $p=h^2q$ with $h$ a sign-changing real form.
- In the proof of Theorem 3.7 (p. 7), a linear $h$ leaves a nonnegative quartic $q$, to which Hilbert’s theorem on ternary quartics applies; if $\deg h\ge 2$, the nonnegative factor $q$ is constant or quadratic, with the quadratic case following from [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md) over the reals.

## Expansion

Formalize both conclusions from the same hypothesis on the number of distinct real projective zeros.

## Sources

- M.-D. Choi, T. Y. Lam and B. Reznick, [*Real Zeros of Positive Semidefinite Forms. I*](https://doi.org/10.1007/BF01215051), *Math. Z.* **171** (1980), 1–26. See the projective counting convention on p. 1, Main Theorem (A) on p. 2, and Theorems 3.5 and 3.7 on pp. 6–7.
- [Hilbert’s three-square theorem for ternary quartics](https://github.com/facebookresearch/atlas-lean/blob/af69ea9f5566d57ce13751e9799afe5de4894637/graph/roadmap/Algebra/zeros-of-polynomials/zeros-of-positive-semidefinite-ternary-forms/hilbert-three-square-theorem/three-quadratic-squares.md) is the quartic input cited by Choi, Lam and Reznick in the proof of Theorem 3.7.
