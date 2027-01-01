# Nonnegativity of normalized trace polynomials on real symmetric matrices of every size is decidable

The following problem is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): given a positive integer $k$ and a [normalized trace polynomial](trace-polynomials.md) $f(X_1,\dots,X_k)$ with rational coefficients, is $f(M_1,\dots,M_k)\ge0$ for every $n\ge1$ and all real symmetric $n\times n$ matrices $M_1,\dots,M_k$?

## Expansion

A good expansion links pages for two steps no wiki page states: the form of [the reduction to a semialgebraic set](half-degree-principle-for-power-mean-polynomials.md) for several groups of variables, which the source uses for more than one matrix variable by proceeding in the same way (p. 33); and the computability of quantifier elimination over the reals.

## Depends on

- [Trace polynomials and normalized trace polynomials](trace-polynomials.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonnegativity of power mean polynomials in all numbers of variables reduces to a semialgebraic set](half-degree-principle-for-power-mean-polynomials.md)
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): a real symmetric matrix has real eigenvalues and is orthogonally diagonalizable, so its normalized traces of powers are power means of its eigenvalues.
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Quantifier elimination yields quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Sources

- J. Acevedo, G. Blekherman, S. Debus and C. Riener, "The Wonderful Geometry of the Vandermonde map", *Foundations of Computational Mathematics* 26(4):2005–2051, 2026 (online 2025), doi:[10.1007/s10208-025-09718-6](https://doi.org/10.1007/s10208-025-09718-6) (not read; unverified); read in [arXiv:2303.09512v2](https://arxiv.org/abs/2303.09512v2), whose numbering is used: Definition 6.4, Theorem 6.5 and its proof (Section 6.2).
