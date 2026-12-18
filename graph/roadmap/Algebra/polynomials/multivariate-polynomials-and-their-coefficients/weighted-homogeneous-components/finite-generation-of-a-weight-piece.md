# Finite generation of a positive-weight polynomial piece

Let $R$ be a commutative semiring with identity, let $I$ be a **finite** set of indeterminates, and give each $i\in I$ a strictly positive integer weight $w(i)$. For every $n\in\mathbb N$, the $R$-submodule of $R[X_i\mid i\in I]$ consisting of polynomials whose nonzero monomials all have weight $n$ is finitely generated. Here the weight of $X^a$ is $\sum_i a_i w(i)$. This concerns the entire degree-$n$ piece, not the components of a fixed polynomial. The assertion allows $I$ to be empty and $n=0$.

## Related results

- [Finite weighted Homogeneous Submodule](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/finite-weighted-homogeneous-submodule.md), for multidegrees in $\mathbb N^r$ over a field.

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, lines 111–127, counts the monomials of fixed weight for finitely many positively graded generators to obtain a finite module in the Noetherian graded-ring setting with Artinian degree-zero ring. The pinned statement concerns a polynomial semiring and needs no such ring-theoretic finiteness hypotheses.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.weightedHomogeneousSubmodule_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L157 "MvPolynomial.weightedHomogeneousSubmodule_fg").
