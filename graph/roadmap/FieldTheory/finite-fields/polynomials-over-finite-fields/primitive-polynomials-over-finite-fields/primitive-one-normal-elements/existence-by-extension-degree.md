# Existence of primitive 1-normal elements by extension degree

Let $q$ be a prime power and $n\ge 2$ an integer. Write $E=\mathbb F_{q^n}$. A nonzero element $\alpha\in E$ is **primitive** if its multiplicative order is $q^n-1$. It is **1-normal over $\mathbb F_q$** if its Frobenius conjugates span a subspace of codimension one, that is, if

$$\dim_{\mathbb F_q}\operatorname{span}_{\mathbb F_q}\{\alpha^{q^i}:0\le i<n\}=n-1.$$

If $n\ge 3$, some $\alpha\in E^\times$ is both primitive and 1-normal over $\mathbb F_q$. If $n=2$, no element of $E^\times$ has both properties.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md), for the base field and its finite extension.
- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md) and [its powers as the Galois group](../../../structure-of-finite-fields/galois-group-is-generated-by-frobenius.md), as in the [field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §4.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), applied in $E^\times$.
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md) and [finite-dimensional vector spaces](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), over $\mathbb F_q$.

## Proof depends on

- [Orders on Frobenius-stable lines](orders-on-frobenius-lines.md), for the obstruction when $n=2$.
- [Frobenius annihilators and conjugate spans](frobenius-annihilator.md), for the dimension test.
- [A joint sieve for a prescribed Frobenius annihilator](primitive-hyperplane-sieve.md), for a generator with annihilator $(X^n-1)/(X-1)$ outside the table on that page.
- [Quotient rings](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), [powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md) and [the tower law for dimensions](../../../../../LinearAlgebra/bases-and-dimension/tower-law.md), for the order and rank tests in the remaining cases.
- [Subfields of a finite field](../../../structure-of-finite-fields/subfields-correspond-to-divisors.md) and [isomorphism of finite fields of equal size over a common base](../../../nonempty-alg-equiv-of-card-eq.md), for transferring witnesses.

## Expansion

The sieve separates the squarefree and repeated-factor cases according to whether the characteristic divides $n$. For each of the 19 pairs in its table the remaining check needs a single element with both the specified order and the specified rank, not separate witnesses for the two conditions.

## Related results

- [Order of the root of a primitive polynomial](../root-order-of.md), for primitivity expressed using the distinguished root of a primitive polynomial.
- [Normal basis theorem](../../../../galois-theory/finite-galois-extensions/normal-basis-theorem.md), which concerns an orbit spanning the entire extension.
- [Self-dual normal bases of finite fields](https://github.com/facebookresearch/atlas-lean/blob/6400cacfe2713f20e17baf47e8326671c3256742/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/self-dual-normal-bases-of-finite-fields/README.md), which additionally concern the trace pairing on a full orbit basis.

## Sources

- L. Reis and D. Thomson, [*Existence of primitive 1-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2018.02.002), *Finite Fields and Their Applications* **51** (2018), 238–269 (not read; unverified).
- Locators in [arXiv:1710.06131v1](https://arxiv.org/pdf/1710.06131v1) of the same work: for the notion of $k$-normality attributed there to S. Huczynska, G. L. Mullen, D. Panario and D. Thomson, Definition 1.1, p. 2 (not read; unverified); for the two conclusions, Theorem 1.3, p. 3 and §6, p. 21 (not read; unverified).
- In that version: orbit dimension, Proposition 2.3, p. 4 (not read; unverified); character estimate, Proposition 3.2, §3 (not read; unverified); characteristic cases and finite checks, §§4–5 (not read; unverified); order obstruction and quadratic case, Lemma 4.5 and Corollary 4.6, p. 11 (not read; unverified).

The sieve and finite checks linked above are derived here, not attributed to those locators.
