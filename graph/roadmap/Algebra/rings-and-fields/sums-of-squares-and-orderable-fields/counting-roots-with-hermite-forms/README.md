# Counting roots over real closed fields with Hermite forms

A companion matrix packages the coefficients of a monic polynomial into traces. Those traces define a quadratic form even before the field is ordered. Over a real closed field, the rank and signature of the form answer different root-counting questions. Nonreal conjugate pairs add to the rank but cancel in the signature; a polynomial weight can suppress a root or record a sign. The counts are of distinct roots, not their multiplicities.

## Constructing the form

- [Traces of a polynomial evaluated on a split companion matrix](companion-traces.md)
- [The Hermite form of a monic polynomial with a weight](weighted-form.md)
- [The Hermite form as a sum over the roots of a split polynomial](split-expression.md)

## Counting distinct roots

- [Real roots and conjugate pairs in the Hermite form](real-and-conjugate-blocks.md)
- [Rank and signature count roots with a nonvanishing weight](one-condition.md)
- [The signature of the unweighted Hermite form counts real roots](no-condition.md)
- [Counting roots satisfying several strict sign conditions](several-conditions.md)

## Related results

- [Real closed field](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md) and [Nonnegative elements are exactly the squares](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md) describe the field hypothesis and its order.
- [Sturm's theorem](../../../zeros-of-polynomials/sturm-s-theorem/sturm.md) counts roots on a real interval from sign variations; it is a different count with different hypotheses.
- [Extending an ordered field embedding to an algebraic ordered extension](https://github.com/facebookresearch/atlas-lean/blob/1a678f3d7b1d7fe59ca17ba5c7d38f20dd2d6eef/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/real-closures-of-an-ordered-field/extending-an-ordered-embedding.md) uses comparison of root counts over a common ordered base in the proof of the embedding theorem.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Remark 1.6.1(h)–(k), Definition 1.6.2, Remark 1.6.3, Proposition 1.6.4, Theorem 1.6.5 and Corollaries 1.6.6–1.6.7, printed pp. 24–28.
