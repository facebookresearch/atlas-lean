# The residue-field and radical tests for weak nil cleanness

Let $R$ be a commutative ring with identity, $N$ its nilradical and $J$ its Jacobson radical. Then $R$ is weakly nil clean if and only if all of the following hold:

- Every prime ideal of $R$ is maximal.
- For each maximal ideal $M$, the field $R/M$ is isomorphic to $\mathbb F_2$ or to $\mathbb F_3$.
- There is **at most one maximal ideal** $M$ with $R/M\cong\mathbb F_3$.

Equivalently, $R/N$ is isomorphic to a Boolean ring, to $\mathbb F_3$, or to $B\times\mathbb F_3$ for a Boolean ring $B$. One may use $R/J$ in the same list of ring types provided one also requires $J$ to be nil.

In terms of the decomposition property alone, $R$ is weakly nil clean exactly when $R/N$ is weakly nil clean, and exactly when **both** $R/J$ is weakly nil clean and every element of $J$ is nilpotent.

## Depends on

- [Weakly nil clean decompositions in a commutative ring](signed-decompositions.md)
- [Boolean ring](../boolean-ring.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/maximal-ideal-field.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Krull dimension of a commutative semiring](../../../../RingTheory/local-rings/krull-dimension/krull-dimension.md), for the condition on chains of prime ideals.
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for the nilradical, the radical of zero.
- [Units characterization of the Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/jacobson-radical-unit-characterization.md), for the Jacobson radical, the intersection of the maximal ideals.

## Proof depends on

- [Weak nil cleanness across a nil ideal](nil-quotients.md)
- [Reduced rings in which every element is a signed idempotent](reduced-rings.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md), for the quotient onto the product of the residue fields at two distinct maximal ideals.
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md), applied to zero; when every prime is maximal, it identifies the nilradical with the intersection of the maximal ideals.
- The proof of Theorem 1.17, pp. 415–416, uses the residue-field embedding of the reduced quotient and the fact that the signed-idempotent condition passes to subrings of a reduced weakly nil clean ring. Two distinct three-element residue fields are ruled out by Proposition 1.9(ii).

## Expansion

Formalize the equivalences in Danchev–McGovern, Theorem 1.17 and Corollary 1.18 (pp. 415–416).

## Related results

- [Prime quotients of Boolean rings are two-element fields](../quotient-at-a-prime.md)
- [An idempotent in the image of a ring map with nil kernel lifts](https://github.com/facebookresearch/atlas-lean/blob/bb48284e3e579a84f8b3a85415224d346ba99751/graph/roadmap/Algebra/rings-and-fields/idempotent-lifts-through-nil-ideals/lifting-one-idempotent.md)

## Sources

- P. V. Danchev and W. Wm. McGovern, [*Commutative weakly nil clean unital rings*](https://doi.org/10.1016/j.jalgebra.2014.12.003), *Journal of Algebra* 425 (2015), 410–422, Theorem 1.17 and its proof, pp. 415–416; Corollary 1.18, p. 416.
