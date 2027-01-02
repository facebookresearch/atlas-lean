# Weakly nil clean decompositions in a commutative ring

A commutative ring $R$ with identity is **weakly nil clean** if, for each $x\in R$, there are elements $v,e\in R$ such that $v^s=0$ for some integer $s\ge1$, $e^2=e$, and

$$x=v+e\qquad\text{or}\qquad x=v-e.$$

Thus $v$ is nilpotent and $e$ is idempotent. The choice of sign is made for the element $x$, not once for the whole ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../commutative-ring-with-identity.md)
- [Nilpotence for natural number powers](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/nilpotence-for-natural-powers.md), for the power condition on $v$.
- [Idempotent element for a multiplication](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md), for the equation $e^2=e$.
- [Nilradical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md), for the positive exponent convention in a commutative ring.

## Proof depends on

- None beyond the statement prerequisites; this is a definition.

## Expansion

The elementwise predicate takes $x$ as input. Its witnesses are a nilpotent $v$ and an idempotent $e$
with $x=v+e$ or $x=v-e$. The ring predicate quantifies over $x$ before the witnesses and the choice of sign.

The remaining comparison is the equivalence, for ring powers, between allowing an exponent $n\ge 0$
and requiring an exponent $s\ge 1$ in the vanishing condition on $v$, including in the zero ring.

## Related results

- [Clean commutative ring](../../../../RingTheory/commutative-rings/clean-commutative-rings/clean-decomposition.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, *Commutative weakly nil clean unital rings*, *Journal of Algebra* 425 (2015), 410–422, doi:10.1016/j.jalgebra.2014.12.003, standing assumptions on p. 410 and Definition 1.8 on p. 412 (not read; unverified).
