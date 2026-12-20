# Weakly nil clean decompositions in a commutative ring

A commutative ring $R$ with identity is **weakly nil clean** if, for each $x\in R$, there are elements $v,e\in R$ such that $v^s=0$ for some integer $s\ge1$, $e^2=e$, and

$$x=v+e\qquad\text{or}\qquad x=v-e.$$

Thus $v$ is nilpotent and $e$ is idempotent. The choice of sign is made for the element $x$, not once for the whole ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../commutative-ring-with-identity.md)
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for nilpotent elements, i.e. the radical of the zero ideal.

## Proof depends on

- None beyond the statement prerequisites; this is a definition.

## Expansion

Define the signed decomposition predicate of Danchev–McGovern, Definition 1.8 (p. 412).

## Related results

- [Clean commutative ring](https://github.com/facebookresearch/atlas-lean/blob/d169c4a71bf4665ccbf4f73743179d9cb733a7dc/graph/roadmap/RingTheory/commutative-rings/clean-commutative-rings/clean-decomposition.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://doi.org/10.1016/j.jalgebra.2014.12.003), *Journal of Algebra* 425 (2015), 410–422, Definition 1.8, p. 412; commutativity and identity are the standing assumptions on p. 410.
