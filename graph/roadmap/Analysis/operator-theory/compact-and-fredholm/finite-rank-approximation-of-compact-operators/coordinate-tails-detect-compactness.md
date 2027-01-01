# Coordinate tails of a bounded operator detect compactness

Let $H$ be an infinite-dimensional separable complex Hilbert space with an orthonormal basis $(e_j)_{j\ge1}$. For $n\ge1$ let $P_n$ be the orthogonal projection onto the span of $e_1,\dots,e_n$, and let $Q_n=I-P_n$. For a bounded operator $K$ on $H$ the following are equivalent:

1. $K$ is compact;
2. $\|KQ_n\|\to0$;
3. $\|Q_nK\|\to0$;
4. $\|Q_nKQ_n\|\to0$.

The first statement does not mention the basis. So each of the other three holds for all orthonormal bases of $H$ or for none.

## Depends on

- [Compact Endomorphism Ideal](../calkin/compact-endomorphism-ideal.md)
- [An infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](../../../hilbert-spaces/separable-hilbert-spaces/exists-hilbert-basis-nat.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Parseval’s identity for a Hilbert basis](../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for $Q_nx\to0$ for each $x$
- [Compact right composition upgrades strong convergence](strong-convergence-after-a-compact-factor/compact-right-composition-upgrades-strong-convergence.md), applied to the operators $Q_n$
- [Adjoints preserve compact operators](../calkin/compact-endomorphism-ideal-star-closed.md)
- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md), for norm limits
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Adjoint preserves the operator norm](../../bounded-operators/douglas-factorization-lemma/norm-adjoint.md), for $\|KQ_n\|=\|Q_nK^*\|$
- [The operator norm is submultiplicative](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md), for $\|Q_nKQ_n\|$
- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md)

## Expansion

Compare the statement with the cited lemma, which concerns the second item. The proof goes from 1 to 3, from there to 2 by adjoints, and back to 1 by finite-rank approximation.

## Related topics

- [The essential norm from orthonormal coordinate tails](essential-norm-from-orthonormal-coordinate-tails.md), the limits of the tail norms for an operator that is not compact

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), Lemma 6.9 and its proof, printed pp. 162–163: background, for the tail $\|KQ_n\|$ of a compact operator.
- The equivalence in this form and its proof are derived here.
