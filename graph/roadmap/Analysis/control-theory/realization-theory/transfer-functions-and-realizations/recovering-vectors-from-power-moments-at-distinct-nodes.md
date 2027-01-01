# Vectors are recovered from their first $r$ power moments at $r$ distinct real nodes

Let $X$ be a real vector space, $r\ge1$, $s_1,\dots,s_r$ pairwise distinct real numbers and $C_1,\dots,C_r\in X$. Put $M_m=\sum_{j=1}^rs_j^mC_j$ for $m=0,1,\dots,r-1$, with $s_j^0=1$. Write the $j$-th Lagrange basis polynomial of the nodes $s_1,\dots,s_r$ as $\ell_j(s)=\prod_{i\ne j}(s-s_i)/(s_j-s_i)=\sum_{m=0}^{r-1}a_{jm}s^m$. Then

$$C_j=\sum_{m=0}^{r-1}a_{jm}M_m\qquad(j=1,\dots,r).$$

So $M_0,\dots,M_{r-1}$ determine $C_1,\dots,C_r$: equivalently, the Vandermonde system $\sum_js_j^mC_j=M_m$, $0\le m\le r-1$, has exactly one solution in $X^r$ for arbitrary right-hand sides in $X^r$: the displayed coefficients form a real square matrix that is a left inverse of the system's matrix, hence a two-sided inverse, and both matrix identities act entrywise on $X^r$. This applies, for instance, to $X$ the space of bounded operators on a real Hilbert space.

## Depends on

- Real vector spaces and real polynomials (plain text).

## Proof depends on

- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): a left inverse of a square real matrix is a two-sided inverse.
- [Evaluated Lagrange basis polynomial](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)
- [Lagrange basis polynomials equal one at their own node](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-self.md)
- [Lagrange basis polynomials vanish at the other nodes](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis-of-ne.md)
- Expanding the product defining $\ell_j$ gives a polynomial of degree at most $r-1$ (plain text).

## Related topics

- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md): the determinant of the scalar system, nonzero for distinct nodes.

## Expansion

- Formalize the recovery of vectors from their power moments at distinct real nodes.

## Sources

- The result is derived here.
