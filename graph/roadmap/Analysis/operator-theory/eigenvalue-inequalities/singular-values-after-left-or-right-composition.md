# Singular values after left or right composition by a bounded operator

Let $K$ be compact and $A$ bounded on a complex separable Hilbert space. For any compact $T$ write $s_j(T)$, $j=1,2,\ldots$, for the square roots of the positive eigenvalues of $T^*T$ in decreasing order with multiplicity, using zeros after the last positive value if there are finitely many. Then at each index $j$,

$$ s_j(AK)\le\|A\|\,s_j(K),\qquad s_j(KA)\le\|A\|\,s_j(K). $$

These estimates bound individual entries of the ordered sequence. They do not assume that the sequence belongs to any $\ell^p$ space.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the bound uses the operator norm of the factor that need not be compact.
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the singular values are read from the positive product with the Hilbert adjoint.

## Proof depends on

- [Compact operators as a closed star ideal](../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md): both compositions and their adjoints are compact.
- [Maximum principle for compact self-adjoint operators](../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-nonzero-eigenvalue-enumeration.md): apply the ordered eigenvalue decomposition to $K^*K$ and $(AK)^*(AK)$. If $s_j(AK)>0$, take a unit vector in the span of the first $j$ right singular vectors of $AK$ orthogonal to the first $j-1$ right singular vectors of $K$. Such a vector exists by the dimension count. On it $s_j(AK)\le\|AKx\|\le\|A\|\,\|Kx\|\le\|A\|s_j(K)$. If $K$ has rank less than $j$, then so does $AK$.
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): the $j-1$ inner-product constraints on the $j$-dimensional span leave a nonzero vector. For the other composition use $(KA)^*=A^*K^*$: the positive eigenspaces of $T^*T$ and $TT^*$ at $s^2>0$ correspond via $T/s$ and $T^*/s$, so adjoints have the same ordered singular values and $\|A^*\|=\|A\|$.

## Related topics

- [Eckart–Young theorem in operator norm](eckart-young-best-rank-approx-operator-n.md): best lower-rank approximation in operator norm gives the matrix version via multiplication of an approximant. That page is finite-dimensional and numbers its singular values from zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174), AMS Graduate Studies in Mathematics 157 (2014), §6.2, (6.10) and the following explanation, printed p. 162; for the singular-vector and adjoint conventions see Theorem 6.7, (6.7), p. 161. The first estimate follows after Lemma 6.8 and the source obtains the second by adjunction.
