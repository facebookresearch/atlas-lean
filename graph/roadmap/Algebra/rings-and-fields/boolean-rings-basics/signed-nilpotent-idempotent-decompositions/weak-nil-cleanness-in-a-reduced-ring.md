# Weak nil cleanness in a reduced commutative ring

Let $R$ be a reduced commutative ring with identity. This means that for every $v\in R$, if $v^n=0$ for some integer $n\ge1$, then $v=0$. The following conditions are equivalent:

1. $R$ is weakly nil clean: for every $x\in R$ there are $v,e\in R$ with $v$ nilpotent and $e^2=e$ such that $x=v+e$ or $x=v-e$.
2. $R$ satisfies the signed-idempotent condition: for every $x\in R$, either $x$ or $-x$ is idempotent.
3. For every $x\in R$, either $x^2=x$ or $x^2=-x$.
4. $R$ is isomorphic as a ring to a Boolean ring, to $\mathbb F_3$, or to $B\times\mathbb F_3$ for some Boolean ring $B$.

A Boolean ring has $b^2=b$ for every element $b$ and need not be finite. The field $\mathbb F_3$ consists of the residues modulo three. The product has componentwise operations and just one three-element field factor. Ring isomorphisms preserve the identity. The zero ring is allowed as a Boolean ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../commutative-ring-with-identity.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md), with zero radical for the zero ideal in a reduced ring.
- [Weakly nil clean decompositions in a commutative ring](signed-decompositions.md)
- [The signed-idempotent condition](signed-idempotent-condition.md)
- [Boolean ring](../boolean-ring.md)
- [Field](../../field.md)
- [Eliminating the nilpotent summand in a reduced ring](eliminating-the-nilpotent-summand.md)
- [Ring types for the signed-idempotent condition](ring-types-for-signed-idempotents.md)

## Proof depends on

- The two equivalences listed above, together with the identity $(-x)^2=x^2$ in a ring.

## Related results

- [Prime quotients of Boolean rings are two-element fields](../quotient-at-a-prime.md)
- [Product decompositions and idempotents](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://home.fau.edu/wmcgove1/web/Papers/DM2015.pdf), *Journal of Algebra* 425 (2015), 410–422, ring convention on p. 410, Definition 1.8, p. 412, and Theorem 1.13(i)–(iv), p. 414, with the proof on p. 415. On p. 414, immediately before Theorem 1.13, Danchev and McGovern credit M. S. Ahn and D. D. Anderson with the signed-idempotent classification.
- Mathlib: [neg_sq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L148 "neg_sq") for the square of a negative.
