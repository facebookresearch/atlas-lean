# The signature of the unweighted Hermite form counts real roots

Let $R$ be a real closed field, ordered so that its nonnegative elements are exactly its squares, let $C=R(\mathrm i)$, and let $f\in R[X]$ be monic. The rank of the unweighted Hermite form $H(f)=H(f,1)$ is the number of distinct roots of $f$ in $C$. Its signature is the number of distinct roots of $f$ in $R$.

No squarefreeness of $f$ is assumed. Each root contributes only once to the count in its respective field, even when its multiplicity in the polynomial is greater than one.

## Depends on

- [The Hermite form of a monic polynomial with a weight](weighted-form.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Real closed field](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [In an ordered real closed field the nonnegative elements are the squares](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)

## Proof depends on

- [Rank and signature count roots with a nonvanishing weight](one-condition.md)

## Expansion

Specialize the weight to the constant one in Schweighofer, Corollary 1.6.6, p. 27.

## Related results

- [Sturm's theorem](../../../zeros-of-polynomials/sturm-s-theorem/sturm.md)
- [Extending an ordered field embedding to an algebraic ordered extension](https://github.com/facebookresearch/atlas-lean/blob/1a678f3d7b1d7fe59ca17ba5c7d38f20dd2d6eef/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/real-closures-of-an-ordered-field/extending-an-ordered-embedding.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Corollary 1.6.6, printed p. 27.
