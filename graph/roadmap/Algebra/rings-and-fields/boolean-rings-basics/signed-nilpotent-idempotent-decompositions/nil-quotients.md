# Weak nil cleanness across a nil ideal

Let $R$ be a commutative ring with identity. Every homomorphic image of a weakly nil clean $R$ is weakly nil clean. If $I$ is a nil ideal of $R$, then

$$R\text{ is weakly nil clean}\quad\Longleftrightarrow\quad R/I\text{ is weakly nil clean}.$$

Here *nil* means that every element of $I$ is nilpotent. The hypothesis does not require a single power of the ideal to vanish.

There is no corresponding closure under finite direct products: although $\mathbb F_3$ is weakly nil clean, $\mathbb F_3\times\mathbb F_3$ is not.

## Depends on

- [Weakly nil clean decompositions in a commutative ring](signed-decompositions.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for the elementwise nil condition on the ideal.
- [Field](../../field.md)

## Proof depends on

- The proof of Proposition 1.9(i), p. 413, passes decompositions to the quotient and lifts an idempotent back through the nil ideal. In the reverse direction, if the image of an element is nilpotent then some power lies in the nil ideal, so the element itself is nilpotent.
- For the product obstruction, Proposition 1.9(ii), p. 413, gives the two-factor example and leaves its verification to the reader.

## Expansion

Formalize Proposition 1.9(i)–(ii) of Danchev–McGovern (p. 413), including the idempotent lift in the reverse implication.

## Related results

- [An idempotent in the image of a ring map with nil kernel lifts](https://github.com/facebookresearch/atlas-lean/blob/bb48284e3e579a84f8b3a85415224d346ba99751/graph/roadmap/Algebra/rings-and-fields/idempotent-lifts-through-nil-ideals/lifting-one-idempotent.md)
- [Product decompositions and idempotents](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://doi.org/10.1016/j.jalgebra.2014.12.003), *Journal of Algebra* 425 (2015), 410–422, Proposition 1.9(i)–(ii), p. 413, including the discussion of the three-element field immediately before the proposition.
