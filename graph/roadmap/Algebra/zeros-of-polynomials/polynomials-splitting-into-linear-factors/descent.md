# Descending a split factorization through an injective coefficient map

Let $\varphi:R\to S$ be an injective unital homomorphism from a commutative ring $R$ to a commutative integral domain $S$. Let $f\in R[X]$, and denote the polynomial with its coefficients mapped by $\varphi$ by $f_\varphi$. Suppose $f_\varphi$ splits over $S$ and every entry in its root multiset lies in $\varphi(R)$. Then $f$ splits over $R$.

There is no monicity hypothesis. For the zero polynomial the root multiset used in the range condition is empty.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Corollary 1.47, p. 26, for descent from an algebraically closed field to an intermediate field containing the roots. The general statement uses an injective ring map and splitting of the single mapped polynomial.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.of_splits_map_of_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L340 "Polynomial.Splits.of_splits_map_of_injective").
