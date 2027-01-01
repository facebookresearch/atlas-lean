# Unitary equivalence of compact self-adjoint operators

Let $S$ and $T$ be compact self-adjoint operators on the same complex Hilbert space $H$.

1. There is a unitary operator $U$ with $S=UTU^*$ if and only if $\dim\ker(S-\lambda)=\dim\ker(T-\lambda)$ for every real $\lambda$. For $\lambda=0$ the dimension is the cardinality of an orthonormal basis of the kernel.
2. The dimensions agree for every $\lambda\ne0$ if and only if the [eigenvalue lists](positive-and-negative-eigenvalue-lists.md) of $S$ and $T$ agree: $p_j(S)=p_j(T)$ and $q_j(S)=q_j(T)$ for all $j\ge1$. In particular the lists do not change under conjugation by a unitary operator.

If $H$ is separable of infinite dimension, the condition for $\lambda=0$ cannot be left out in item 1.

## Depends on

- [Positive and negative eigenvalue lists of a compact self-adjoint operator](positive-and-negative-eigenvalue-lists.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Positive and negative eigenvalue lists of a compact self-adjoint operator](positive-and-negative-eigenvalue-lists.md)
- [Characterizations of a maximal orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/characterizations-of-a-maximal-orthonormal-family.md), for the completeness of the family of eigenvectors
- [Coordinates of a vector in a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/coordinates-in-a-hilbert-basis.md), for the unitary operator that maps one orthonormal basis to another one with the same index set: the coordinates of the first, followed by the inverse of the coordinates of the second
- [Compact operators as a closed star ideal](../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md), for the compactness of the two operators in the example with different kernels
- Every Hilbert space has an orthonormal basis (Mathlib, `exists_hilbertBasis_extension`), here for the kernels

## Expansion

Compare the statement with a textbook account of the unitary invariants of a compact self-adjoint operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6 and (6.6), printed p. 160: background, for the spectral decomposition of a compact self-adjoint operator.

The statement in this form and its proof are derived here.
