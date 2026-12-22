# Prime and maximal ideals in filtered systems of rings

Consider a diagram of commutative rings with identity over a nonempty small filtered category, with unital transition maps, colimit $L$ and structure maps $\iota_j:R_j\to L$. Let $A_j$ be an ideal of $R_j$ at each stage, with the image of $A_i$ contained in $A_j$ along every arrow $i\to j$. Set $A=\bigcup_j\iota_j(A_j)$.

- If every $A_j$ is prime, then $A$ is prime in $L$.
- If every $A_j$ is maximal, then $A$ is maximal in $L$.

## Depends on

- [Prime ideal of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [The ring of stage representatives in a filtered colimit](ring-of-stage-representatives.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [An ideal is prime if and only if its quotient ring is an integral domain](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal-iff-quotient-domain.md)
- [Quotients by compatible ideals in a filtered diagram](quotients-by-compatible-ideals.md)
- [A filtered colimit of integral domains is an integral domain](filtered-colimit-of-domains.md)
- [A filtered colimit of fields is a field](filtered-colimit-of-fields.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (7.15), p. 46, and its solution, p. 184, using the quotient criteria of (2.9) and (2.17); Exercise (7.16), p. 46, and its solution, p. 184, identify the limit ideal with the union of the stage images.
