# Ring types for the signed-idempotent condition

Let $R$ be a reduced commutative ring with identity. This means that for every $v\in R$, if $v^n=0$ for some integer $n\ge1$, then $v=0$. The signed-idempotent condition, that each $x\in R$ or its negative is idempotent, holds if and only if $R$ is isomorphic as a ring to a Boolean ring, to $\mathbb F_3$, or to $B\times\mathbb F_3$ for some Boolean ring $B$.

A Boolean ring has $b^2=b$ for every element $b$ and need not be finite. The field $\mathbb F_3$ consists of the residues modulo three. The product has componentwise operations and just one three-element field factor. Ring isomorphisms preserve the identity. The zero ring is allowed as a Boolean ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../commutative-ring-with-identity.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), with zero radical for the zero ideal in a reduced ring.
- [The signed-idempotent condition](signed-idempotent-condition.md)
- [Boolean ring](../boolean-ring.md)
- [Field](../../field.md)

## Proof depends on

- [Multiplication-preserving maps preserve idempotent elements](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/multiplicative-images-of-idempotents.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/comaximal-ideals.md)
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)
- [Doubling an element of a Boolean ring gives zero](../adding-an-element-to-itself.md)

## Expansion

Separate the cases arising from the image of $2$ in $R$. For the product case, work with the quotients by $2R$ and $3R$, including the possibility of a zero quotient. Determine the idempotents in the second quotient before identifying its ring type. In the converse direction, coordinate the sign in the Boolean factor with the sign in the three-element field.

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://home.fau.edu/wmcgove1/web/Papers/DM2015.pdf), *Journal of Algebra* 425 (2015), 410–422, ring convention on p. 410 and Theorem 1.13(i)–(ii), p. 414. On p. 414, immediately before Theorem 1.13, Danchev and McGovern credit M. S. Ahn and D. D. Anderson with the signed-idempotent classification.
- Mathlib: [Ideal.quotientMulEquivQuotientProd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L325 "Ideal.quotientMulEquivQuotientProd") for the two-ideal Chinese remainder isomorphism used in the expansion.
