# Vectors are recovered from their Cauchy sums at $r$ distinct real points away from $r$ distinct poles

Let $X$ be a real vector space, $r\ge1$, $s_1,\dots,s_r$ pairwise distinct real numbers, $z_1,\dots,z_r$ pairwise distinct real numbers with $z_k\ne s_j$ for all $j,k$, and $C_1,\dots,C_r\in X$. Put

$$V_k=\sum_{j=1}^r\frac{C_j}{z_k-s_j}\qquad(k=1,\dots,r).$$

With $q(z)=\prod_{i=1}^r(z-s_i)$, $q_j(z)=\prod_{i\ne j}(z-s_i)$ and $L_k$ the $k$-th Lagrange basis polynomial of the nodes $z_1,\dots,z_r$,

$$C_j=\frac1{q_j(s_j)}\sum_{k=1}^rq(z_k)\,L_k(s_j)\,V_k\qquad(j=1,\dots,r),$$

where $q_j(s_j)=\prod_{i\ne j}(s_j-s_i)\ne0$. So $V_1,\dots,V_r$ determine $C_1,\dots,C_r$: the Cauchy system with matrix $\bigl(1/(z_k-s_j)\bigr)_{k,j}$ has exactly one solution in $X^r$ for arbitrary right-hand sides in $X^r$: the displayed coefficients form a real square matrix that is a left inverse of the system's matrix, hence a two-sided inverse, and both matrix identities act entrywise on $X^r$. This applies, for instance, to $X$ the space of bounded operators on a real Hilbert space.

## Depends on

- Real vector spaces and real polynomials (plain text).

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): a left inverse of a square real matrix is a two-sided inverse.
- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): uniqueness of the interpolating polynomial of degree less than $r$, applied coordinatewise.
- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [Lagrange basis polynomials equal one at their own node](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-self.md)
- [Lagrange basis polynomials vanish at the other nodes](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-of-ne.md)
- The finitely many coefficient vectors of an $X$-valued polynomial span a finite-dimensional subspace, in which coordinates in a basis are real polynomials (plain text).

## Expansion

- Formalize the recovery of vectors from their Cauchy sums at distinct real points.

## Sources

- The result is derived here.
