# Nonnegativity of trace polynomials on real symmetric matrices of every size is undecidable

No algorithm decides whether a polynomial in traces of powers of several matrix variables is nonnegative on all tuples of real symmetric matrices of every size, even when only the traces of second, fourth and sixth powers occur, although for matrices of one fixed size the question is decidable, and with normalized traces it becomes decidable for matrices of every size.

**Theorem (Acevedo, Blekherman, Debus and Riener).**

1. The following problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): given a positive integer $k$ and a [trace polynomial](trace-polynomials.md) $f(X_1, \dots, X_k)$ with rational coefficients, is $f(M_1, \dots, M_k) \ge 0$ for every $n \ge 1$ and all real symmetric $n \times n$ matrices $M_1, \dots, M_k$? It stays undecidable when only the symbols $\operatorname{Tr}(X_i^2)$, $\operatorname{Tr}(X_i^4)$, $\operatorname{Tr}(X_i^6)$ occur (Theorem 6.2 of arXiv:2303.09512v2).
2. For each fixed $n\ge1$, the same question restricted to real symmetric $n\times n$ matrices is decidable (Artin; Remark 6.3).
3. With the normalized trace $\frac1n\operatorname{Tr}$ of an $n\times n$ matrix in place of the trace, the question of item 1 is [decidable](normalized-trace-polynomial-nonnegativity-is-decidable.md) (Theorem 6.5).

## Expansion

A good expansion links pages for two steps no wiki page states: the passage between matrices of every finite size and the whole infinite simplex, by density and continuity, for item 1; and the decidability of nonnegativity of a real polynomial in finitely many variables, for item 2.

## Depends on

- [Trace polynomials and normalized trace polynomials](trace-polynomials.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonnegativity of multihomogeneous product symmetric functions on the infinite simplex is undecidable](copositivity-of-product-symmetric-functions-is-undecidable.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): a real symmetric matrix has real eigenvalues and is orthogonally diagonalizable, so $\operatorname{Tr}(A^m)$ is the $m$-th power sum of its eigenvalues.
- [Newton's identities for absolutely summable sequences](../../../../Analysis/sequences-and-series/power-series/newton-s-identities-for-summable-sequences/ramanujan-part1-ch3-entry11-corollary-ne-2.md)
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Nonnegativity of normalized trace polynomials on real symmetric matrices of every size is decidable](normalized-trace-polynomial-nonnegativity-is-decidable.md)

## Sources

- J. Acevedo, G. Blekherman, S. Debus and C. Riener, "The Wonderful Geometry of the Vandermonde map", *Foundations of Computational Mathematics* 26(4):2005–2051, 2026 (online 2025), doi:[10.1007/s10208-025-09718-6](https://doi.org/10.1007/s10208-025-09718-6) (not read; unverified); read in [arXiv:2303.09512v2](https://arxiv.org/abs/2303.09512v2), whose numbering is used: Definition 6.1, Theorem 6.2 and its proof, Remark 6.3 and Theorem 6.5 (Section 6).
- Emil Artin, *Über die Zerlegung definiter Funktionen in Quadrate*, Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg 5 (1927), 100–115 (not read; unverified), the work Acevedo, Blekherman, Debus and Riener cite in Remark 6.3.
