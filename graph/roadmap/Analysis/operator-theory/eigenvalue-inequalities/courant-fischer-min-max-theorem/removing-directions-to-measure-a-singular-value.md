# The least residual operator norm after removing singular directions

Let $K$ be a compact operator on a separable complex Hilbert space $H$. List its positive singular values $s_1\ge s_2\ge\cdots$ with multiplicity: their squares are the nonzero eigenvalues of $K^*K$. For every index $j$ in this list,

$$s_j=\min_{u_1,\ldots,u_{j-1}\in H}\ \sup_{\substack{\|x\|=1\\ x\perp u_1,\ldots,u_{j-1}}}\|Kx\|.$$

The minimum is attained by choosing the first $j-1$ orthonormal right singular vectors, that is, eigenvectors of $K^*K$ for $s_1^2,\ldots,s_{j-1}^2$. The directions over which the minimum is taken need not be orthogonal or independent. At $j=1$ none are removed, so the formula gives $s_1=\|K\|$ when $K\ne0$.

## Depends on

- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): $K$ is a bounded endomorphism that maps the unit ball into a relatively compact set. In particular $K^*K$ is compact.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md): $K^*$ is the Hilbert adjoint, so $K^*K$ is nonnegative self-adjoint and its quadratic form at $x$ is $\|Kx\|^2$.
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md): the remaining directions are the unit sphere of the orthogonal complement of the span of the chosen vectors. The existence of the $j$th positive singular value ensures this sphere is nonempty.

## Proof depends on

- [Maximum principle for compact self-adjoint operators](../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-nonzero-eigenvalue-enumeration.md): apply the ordered compact self-adjoint maximum principle to $K^*K$. On the complement of its first $j-1$ eigenvectors the quadratic form at a unit vector is at most $s_j^2$, and the $j$th eigenvector attains that value. Hence the displayed supremum for this choice is exactly $s_j$. Equal successive singular values cause no change: the eigenvectors are counted with multiplicity.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): for arbitrary $u_1,\ldots,u_{j-1}$, the $j-1$ orthogonality conditions on the span of the first $j$ right singular vectors have a nonzero common solution. Normalize it to a unit vector $x=\sum_{i=1}^j c_i e_i$. Then $\|Kx\|^2=\sum_{i=1}^j s_i^2|c_i|^2\ge s_j^2$, so no competing choice gives a smaller supremum. These two bounds are the compact positive-operator case of the variational argument.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=173), AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.7, (6.7)–(6.8), and Lemma 6.8, (6.9), printed p. 161; see §4.4, (4.37)–(4.41), pp. 140–141, for the orthogonality constraints and the dimension argument. The index here is one-based throughout.
