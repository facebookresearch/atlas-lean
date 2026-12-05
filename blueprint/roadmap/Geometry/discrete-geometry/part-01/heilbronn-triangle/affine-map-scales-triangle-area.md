# Scaling triangle areas by an affine map

For $p,q,r\in\mathbb R^2$, write $A(p,q,r)=\tfrac12|\det(q-p,r-p)|$, where the two vectors in the determinant are columns. Let $F(x)=Lx+c$ with $L$ a real $2\times2$ matrix and $c\in\mathbb R^2$. Then

$$
A(F(p),F(q),F(r))=|\det L|\,A(p,q,r).
$$

If $L$ is invertible and every triangle of three distinct points of a finite set $P$ has area at least $a$, then $F(P)$ has the same cardinality as $P$, and every triangle of three distinct points of $F(P)$ has area at least $|\det L|a$.

## Depends on

- [Oriented triangle area](../convex-and-general-position-of-point-sets/oriented-triangle-area.md)

## Remarks

The translation cancels from both difference vectors. The matrix having the two new difference vectors as columns is $L$ times the original column matrix, so multiplicativity of the determinant gives the factor $|\det L|$ after taking absolute values. In the invertible case each distinct triple of image points has a distinct preimage triple. If the map varies with the configuration, the determinant factor must be tracked at each size.

## Sources

- The mathlib Community, [*mathlib4*, `Matrix.det_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140-L141), for determinant multiplicativity.
- [Atlas, `orientedTriangleArea_eq_det`](https://github.com/facebookresearch/atlas-lean/blob/d87e011873a4372df7f55abb975e29a11306ac29/MathlibExt/Geometry/TwoD.lean#L201-L221), for the oriented area determinant formula; subtracting the first column from the other two and taking absolute values gives $A$.
