# Eigenvalue sums for the logarithmic compression gap

Let $A$ be a bounded self-adjoint operator on a complex Hilbert space $H$ with $mI\le A\le MI$, $0<m<M<\infty$. For a closed subspace $S$ write $J:S\to H$ for the inclusion, $P=JJ^*$, $B=J^*AJ$ and $V=(I-P)AJ:S\to S^\perp$. Define the logarithmic compression gap by

$$
 D=\log B-J^*(\log A)J.
$$

Then $D\ge0$, and $\ker D$ is the largest closed $B$-invariant subspace contained in $\ker V$. In particular $D=0$ exactly when $A$ leaves $S$ invariant. A rank-one $V$ need not give a finite-rank $D$.

If $V$ is compact, then $D$ is compact and, for every positive integer $k\le\dim S$, with the latter restriction vacuous in infinite dimension, one has

$$
 \frac{1}{2M^2}\sum_{i=1}^k s_i(V)^2\ \le\ \sum_{i=1}^k\lambda_i(D)\ \le\ \frac{1}{2m^2}\sum_{i=1}^k s_i(V)^2.
$$

Here the singular values $s_i(V)$ are the square roots of the eigenvalues of $V^*V$, and the eigenvalues $\lambda_i(D)$ of $D$ and the singular values of $V$ are ordered from largest to smallest, repeated by multiplicity and padded with zeros if necessary. Both constants are optimal for each $k$ and each fixed pair $m<M$. This is a comparison of eigenvalue sums, not a two-sided operator-order bound by $V^*V$.

## Depends on

- [Compression of an operator to a subspace](../../../operator-theory/eigenvalue-inequalities/cauchy-interlacing-theorem/compression.md): $B$ is the compression of $A$ to $S$, and $V$ is the component of $AJ$ in $S^\perp$.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the logarithms of $A$ and $B$ in the bounded spectral calculus.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): an integral formula for the logarithm through resolvents.
- [Schur complement of an invertible block](../../../../LinearAlgebra/matrix-decompositions/block-elimination-by-schur-complements/schur.md): block elimination for the shifted operators $A+tI$, $t\ge0$, with respect to $S\oplus S^\perp$.
- [Compact operators as a closed star ideal](../../../operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md): compactness of $D$ when $V$ is compact.
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the Neumann series of the resolvent of $B$.
- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): eigenvalue sums of a positive compact operator as maxima over orthonormal families.

## Expansion

A good expansion links:

- the resolvent integral for the logarithm: for $mI\le T\le MI$, $\log T$ is the operator-norm limit as $R\to\infty$ of $\int_0^R\big[(1+t)^{-1}I-(T+tI)^{-1}\big]dt$ (no page yet);
- the compressed resolvent formula: with $R_t=(B+tI)^{-1}$ and $C$ the compression of $A$ to $S^\perp$, $J^*(A+tI)^{-1}J-R_t=R_tV^*(C+tI-VR_tV^*)^{-1}VR_t$ for $t\ge0$ (no page yet);
- the kernel of $D$ as the intersection of the kernels of $VB^j$, $j\ge0$ (no page yet);
- Ky Fan's maximum principle for a positive compact operator: the sum of its $k$ largest eigenvalues is the maximum of $\sum_{j\le k}\langle x_j,Zx_j\rangle$ over orthonormal $k$-tuples (no page yet for compact operators);
- [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md) (the real symmetric matrix case);
- [Schur complement of an invertible block](../../../../LinearAlgebra/matrix-decompositions/block-elimination-by-schur-complements/schur.md);
- [Compact operators as a closed star ideal](../../../operator-theory/compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md);
- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.1, (3.19)–(3.21), printed pp. 102–103, for the bounded spectral calculus and its norm continuity in the multiplier. The main result is derived here.
