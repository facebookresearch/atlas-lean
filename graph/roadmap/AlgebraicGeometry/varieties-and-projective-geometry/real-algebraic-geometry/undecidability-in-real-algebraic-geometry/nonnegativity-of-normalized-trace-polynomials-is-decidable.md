# Nonnegativity of normalized trace polynomials on symmetric matrices of all sizes is decidable

An algorithm decides whether a polynomial in normalized traces of powers of several matrix variables is nonnegative on all tuples of real symmetric matrices of every size.

**Setting (Acevedo, Blekherman, Debus and Riener).** For a variable $X$, $\widetilde{\operatorname{tr}}(X)$ denotes the formal normalized trace symbol. A *normalized trace polynomial* in the variables $X_1, \dots, X_k$ is a polynomial expression in the formal normalized trace symbols of powers of the variables; it is evaluated on an $n \times n$ matrix $A$ through $\widetilde{\operatorname{tr}}(A) = \frac{1}{n}\operatorname{tr}(A)$, and it is *nonnegative* if its evaluation on all real symmetric matrices of all sizes is nonnegative. The input of the decision problem is $k$ and the normalized trace polynomial, given explicitly with rational coefficients.

**Theorem (Acevedo, Blekherman, Debus and Riener).** The following problem is decidable: given a positive integer $k$ and a normalized trace polynomial $f(X_1, \dots, X_k)$, is $f(M_1, \dots, M_k) \ge 0$ for all real symmetric matrices $M_1, \dots, M_k$ of all sizes? (Theorem 6.5 of arXiv:2303.09512v2.) In contrast, the same problem with traces in place of normalized traces is [undecidable](nonnegativity-of-trace-polynomials-is-undecidable.md).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantifier elimination yields quantifier-free formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/is-qf-qe.md)
- [Quantifier elimination preserves truth](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds-qe.md)

## Expansion

Nonnegativity of a normalized trace polynomial is nonnegativity of the associated power-mean polynomials in any number of variables; Timofte's half-degree principle, in the form of Blekherman and Riener's Theorem 3.4 (Lemma 6.10 of the source), reduces this to nonnegativity of a polynomial on a semialgebraic set, which is decidable by quantifier elimination over the reals (the pages linked above); a complete expansion also links a page for that half-degree reduction.

## Sources

- J. Acevedo, G. Blekherman, S. Debus and C. Riener, "The Wonderful Geometry of the Vandermonde map", *Foundations of Computational Mathematics* 26(4):2005–2051, 2026 (online 2025), doi:[10.1007/s10208-025-09718-6](https://doi.org/10.1007/s10208-025-09718-6); read as arXiv:2303.09512v2 ([arXiv](https://arxiv.org/abs/2303.09512v2)), whose numbering is used: Definition 6.4, Theorem 6.5, and Section 6.2 (Theorem 6.8, Definition 6.9, Lemma 6.10 and the proof of Theorem 6.5).
