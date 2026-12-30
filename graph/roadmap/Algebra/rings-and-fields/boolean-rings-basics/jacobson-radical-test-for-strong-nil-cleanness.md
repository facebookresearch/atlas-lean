# Strong nil cleanness and the Jacobson radical

Let $R$ be an associative ring with identity, not necessarily commutative, and let $J(R)$ be the intersection of its maximal left ideals. The following conditions are equivalent:

1. For each $a\in R$ there are $e,u\in R$ with $a=e+u$, $e^2=e$, $eu=ue$ and $u^k=0$ for some positive integer $k$. This is strong nil cleanness.
2. Every element of $J(R)$ is nilpotent and every element of $R/J(R)$ is idempotent.

No common nilpotence exponent is required. The zero ring is allowed.

## Depends on

- [Ring with identity](../ring-with-identity.md)
- [Idempotent element for a multiplication](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Nil left ideal](../../associative-algebras/k-the-s-conjecture/is-nil-left-ideal.md)
- [The Jacobson radical is the intersection of the maximal left ideals](../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/jacobson-radical-as-intersection-of-maximal-left-ideals.md)
- [The canonical homomorphism to a congruence quotient](../ring-congruences-and-quotient-homomorphisms/projection.md), for the quotient by the congruence $x\sim y$ when $x-y\in J(R)$.
- [Boolean ring](boolean-ring.md)

## Proof depends on

- [Exchange and unipotent units from commuting sums](exchange-and-unipotent-units-from-commuting-sums.md)
- [Passing commuting sums to the radical quotient](passing-commuting-sums-to-the-radical-quotient.md)
- [Semiprimitive exchange rings with unipotent units are Boolean](semiprimitive-exchange-rings-with-unipotent-units.md)
- [Subring containing the identity](../subring-with-identity.md): take the commutative subring $T=\mathbb Z[a]$ inside $R$.
- [An idempotent in the image of a ring map with nil kernel lifts](../idempotent-lifts-through-nil-ideals/lifting-one-idempotent.md): restrict the projection to $T\to R/J(R)$. Its kernel $T\cap J(R)$ is nil, and the class of $a$ is in its image.

## Expansion

Compare the left exchange convention and the radical quotient step with Danchev
and Lam, Theorems 2.4, 4.1 and 4.3. For the converse check that the lift belongs
to $\mathbb Z[a]$ and hence commutes with $a$, even when $R$ is noncommutative.

## Sources

- Peter Vassilev Danchev and Tsit-Yuen Lam, [*Rings with unipotent units*](https://doi.org/10.5486/PMD.2016.7405), *Publicationes Mathematicae Debrecen* **88** (2016), nos. 3–4, 449–466, §1, pp. 449–450, for the unital convention and commuting decomposition; Theorem 4.3(4) and (5), pp. 461–462, for the equivalence. Theorems 2.4(2), pp. 451–452, and 4.1, pp. 459–460, supply the radical and exchange ring steps.
- Peter V. Danchev, [*A note on nil-clean rings*](https://doi.org/10.2478/ausm-2020-0020), *Acta Universitatis Sapientiae, Mathematica* **12** (2020), no. 2, 287–293, §1, pp. 287–288, for the commuting convention and the criterion attributed there to Danchev and Lam [4].
- A. J. Diesl, [*Nil clean rings*](https://doi.org/10.1016/j.jalgebra.2013.02.020), *Journal of Algebra* **383** (2013), 197–211, for the terminology as cited by Danchev, p. 288, reference [7] (not read; unverified).
