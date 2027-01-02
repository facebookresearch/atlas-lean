# Two-element commutative rings with identity are isomorphic to Z/2Z

Let $R$ be a [commutative ring with identity](../commutative-ring-with-identity.md) whose only elements are $0$ and $1$, with $0 \neq 1$. Then $R$ is isomorphic as a ring to the [quotient ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md) $\mathbb{Z}/2\mathbb{Z}$ (written $\mathbb{F}_2$).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../commutative-ring-with-identity.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [A ring with identity and a prime number of elements is isomorphic to the integers modulo that prime](../integral-domains-and-fields-of-fractions/rings-of-prime-order.md), at the prime $2$
- [A ring equivalence modulo the principal ideal](../../../NumberTheory/congruences/congruences-modular-arithmetic/the-integer-quotient-presentation-of-a-residue-r/a-ring-equivalence-modulo-the-principal-ideal.md), at $n=2$

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013 (PDF SHA-256 `d3273e492ae9f1fd26d05c54755e20cd5b2707975a3857be3ab31ae11a8376fc`), (1.1)–(1.2), p. 1; (1.2) names the ring $\mathbb{F}_2$ and does not identify it with $\mathbb{Z}/2\mathbb{Z}$.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the isomorphism with $\mathbb{Z}/2\mathbb{Z}$: [ZMod.ringEquivOfPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Basic.lean#L417 "ZMod.ringEquivOfPrime") at the prime $2$, between the ring of integers modulo $2$ and a ring with identity that has exactly two elements, and [Int.quotientSpanNatEquivZMod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/QuotientRing.lean#L38 "Int.quotientSpanNatEquivZMod") at $2$, between the quotient ring $\mathbb{Z}/2\mathbb{Z}$ and the ring of integers modulo $2$.
