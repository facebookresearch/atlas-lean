# The linear coefficient test and the reciprocal-factor alternative

Let $f$ be monic and irreducible over $\mathbb F_2$, with constant coefficient $1$ and degree $n\ge1$. Its Q-transform is irreducible if and only if the coefficient of $X$ in $f$ is $1$.

For an irreducible input of degree **$n>1$**, the alternatives are a self-reciprocal irreducible of degree $2n$, or a product $g g^*$ with $g$ and $g^*$ distinct, irreducible, non-self-reciprocal polynomials of degree $n$. This distinct-factor alternative is not asserted for a linear input.

## Depends on

- [The binary Q-transform](the-binary-transform.md)
- [Four types of binary irreducible polynomials](two-coefficient-types.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Pulling a root back under the reciprocal-sum map](preimages-and-roots.md)
- [The binary Q-transform](the-binary-transform.md)
- [Field theory reading route](../../../extensions-and-closure/field-theory-reading-route.md), §§1 and 4, for minimal polynomials and Frobenius conjugacy in finite fields.
- [Polynomial evaluation commutes with the Frobenius power](../../aeval-pow-card-eq-pow-card.md)

## Expansion

The criterion and the reciprocal-factor dichotomy are previously established results used by the construction. A proof needs to distinguish whether a preimage of a root lies in the original degree-$n$ field or has degree $2n$ over $\mathbb F_2$, and to identify the conjugate sets of inverse preimages. The evaluation identity alone does not prove this dichotomy.

## Related results

- [Zeros at inverse units under polynomial reversal](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/reciprocal-zeros.md), for the distinct ordinary reversal operation on the factors.

## Sources

- The linear-coefficient criterion of [RRV69] is recalled in S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §1, Theorem 1.1, p. 1. The factor alternative is recalled there in §3, Lemma 3.1, p. 3, as a special case of Meyn’s Lemma 4. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
