# Two families in $\mathbb R^d$ with the same Gram matrix differ by one orthogonal map

Let $d\ge1$ and let $(v_i)_{i\in I}$ and $(w_i)_{i\in I}$ be families of vectors of $\mathbb R^d$, with the standard inner product, indexed by the same set $I$ (finite or infinite, possibly empty). If $v_i\cdot v_j=w_i\cdot w_j$ for all $i,j\in I$, then there is an orthogonal linear map $R$ of $\mathbb R^d$ with $Rv_i=w_i$ for every $i\in I$. In particular this holds in $\mathbb R^2$.

## Depends on

- [Gram matrix](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md): the hypothesis says that the two families have the same Gram matrix.
- Orthogonal linear maps of $\mathbb R^d$, those preserving the inner product (plain text).

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../orthonormal-basis-existence-finite-dimensional.md): for $V^\perp$ and $W^\perp$, where $V$ and $W$ are the spans of the two families.
- [A complete subspace has an orthogonal projection](../of-complete-space.md): $\mathbb R^d=V\oplus V^\perp$ and $\mathbb R^d=W\oplus W^\perp$, finite-dimensional subspaces being complete.
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../orthogonal-complement-dimension.md): $\dim V^\perp=\dim W^\perp$ once $\dim V=\dim W$.
- Bilinearity of the inner product, which makes $\sum c_iv_i\mapsto\sum c_iw_i$ a well-defined linear isometry from $V$ onto $W$ (plain text).

## Related topics

- [Gram Equivalence](../vector-identities-and-inequalities/exists-apply-eq-of-inner-eq.md): the finite-family version in a finite-dimensional complex inner product space, whose proof builds the same isometry between the spans.
- [Exists linear Isometry Equiv of inner eq](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/exists-linear-isometry-equiv-of-inner-eq.md): two real bases with the same Gram matrix.

## Expansion

- Formalize the orthogonal map between two families with the same Gram matrix.

## Sources

- The result is derived here.
