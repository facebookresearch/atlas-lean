# Uniform elimination of a fixed matrix size from free sentences

There is an algorithm with two inputs: a closed free formula $\varphi$ with coefficients in
the Gaussian rationals $\mathbb Q(i)$ and a positive integer $s$. At size $s$, each matrix
variable ranges over the Hermitian $s\times s$ complex matrices. For a Hermitian $d\times d$
matrix polynomial in noncommuting variables, an atom tests whether its $ds\times ds$
evaluation is positive semidefinite or positive definite.

The algorithm produces a first-order sentence $\theta_{\varphi,s}$ in the language of
ordered rings, with integer constants, such that

$$
\mathbb R\models\theta_{\varphi,s}
\quad\Longleftrightarrow\quad
\varphi\text{ is true at size }s.
$$

Truth over $\mathbb R$ of an ordered-ring sentence with integer constants is decidable.
In particular, one algorithm decides the displayed condition with both $\varphi$ and $s$
as inputs. For each fixed $\varphi$ its set of true positive sizes is recursive.

## Depends on

- [Free formulas and their truth at a matrix size](free-formulas-on-hermitian-matrix-tuples.md)
- [Terms](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/term.md), [formulas](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/formula.md) and [satisfaction over the reals](../../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds.md) in the language of ordered rings
- [Encoding with a partial decoder](../../../../TheoryOfComputation/computability/encodings-by-finite-words/encoding-with-a-partial-decoder.md) for finite syntax
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md) and the [quadratic form of a positive semidefinite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/dot-product-mul-vec-zero-iff.md)
- [Euclidean division of polynomials over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [Degree of the derivative of a nonconstant polynomial](../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/repeated-roots-of-new-polynomial-pell-factors/multiplicities-and-distinct-roots/derivative-degree.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) for real polynomials
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

The translation and decision procedure are derived here. The following reference is for
context on the distinction between fixed and varying sizes.

- T. Drescher, T. Netzer and A. Thom, *On projections of free semialgebraic sets*, Advances in Geometry 23(2) (2023), 207–214, doi:10.1515/advgeom-2022-0021 (not read; unverified). Numbering follows [arXiv:1709.08424v1](https://arxiv.org/abs/1709.08424v1), §2, Remark 2.2, p. 5 (not read; unverified).
