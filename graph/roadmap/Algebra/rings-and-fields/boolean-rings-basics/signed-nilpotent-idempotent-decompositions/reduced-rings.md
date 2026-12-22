# Reduced rings in which every element is a signed idempotent

Let $R$ be a reduced commutative ring with identity: the only nilpotent element of $R$ is zero. The following conditions are equivalent:

1. $R$ is weakly nil clean.
2. For each $x\in R$, either $x$ or $-x$ is idempotent; equivalently, $x^2=x$ or $x^2=-x$.
3. $R$ is isomorphic to a Boolean ring, to $\mathbb F_3$, or to $B\times\mathbb F_3$ for some Boolean ring $B$.

A Boolean ring here need not be finite. The product case singles out one three-element field, not an arbitrary number of such factors.

## Depends on

- [Weakly nil clean decompositions in a commutative ring](signed-decompositions.md)
- [Boolean ring](../boolean-ring.md)
- [Field](../../field.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for reducedness, which says the radical of zero is zero.

## Proof depends on

- Danchev–McGovern recall the equivalence between the signed-idempotent condition and the listed ring types from Ahn–Anderson, Theorem 1.12, on p. 414. Their proof on p. 415 adds the weakly nil clean condition: reduction forces the nilpotent summand in a decomposition to be zero.

## Expansion

Formalize the reduced-ring equivalences of Danchev–McGovern, Theorem 1.13 (pp. 414–415).

## Related results

- [Prime quotients of Boolean rings are two-element fields](../quotient-at-a-prime.md)
- [Product decompositions and idempotents](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://doi.org/10.1016/j.jalgebra.2014.12.003), *Journal of Algebra* 425 (2015), 410–422, Theorem 1.13 and its proof, pp. 414–415. The signed-idempotent classification is due to M. S. Ahn and D. D. Anderson, as recalled there; Danchev–McGovern add the equivalence with weak nil cleanness.
