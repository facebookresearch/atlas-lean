# Existence of primitive 1-normal elements by extension degree

Let $q$ be a prime power and $n\ge 2$ an integer. Write $E=\mathbb F_{q^n}$. A nonzero element $\alpha\in E$ is **primitive** if its multiplicative order is $q^n-1$. It is **1-normal over $\mathbb F_q$** if its Frobenius conjugates span a subspace of codimension one, that is, if

$$\dim_{\mathbb F_q}\operatorname{span}_{\mathbb F_q}\{\alpha^{q^i}:0\le i<n\}=n-1.$$

If $n\ge 3$, some $\alpha\in E^\times$ is both primitive and 1-normal over $\mathbb F_q$. If $n=2$, no element of $E^\times$ has both properties.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md), for the base field and its finite extension.
- [Field theory reading route](../../../../extensions-and-closure/field-theory-reading-route.md), §4 for the $q$-power Frobenius generating the Galois group over $\mathbb F_q$.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), applied in $E^\times$.
- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), for the $\mathbb F_q$-space spanned by the conjugates.

## Proof depends on

- Reis–Thomson, Proposition 2.3 (v1, p. 4), relates the dimension of the orbit span to the degree of the Frobenius annihilator. Proposition 3.2 (§3) supplies a character-sum estimate for the simultaneous conditions.
- Sections 4 and 5 of Reis–Thomson distinguish whether the characteristic divides $n$; they combine estimates and finite checks to cover the existence cases.
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md) and [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for the order obstruction in Lemma 4.5 and Corollary 4.6 (v1, p. 11): if a nonzero element spans a Frobenius-stable line, $\alpha^{q-1}$ is in $\mathbb F_q^\times$.

## Expansion

Use the two cases of Theorem 1.3 as assembled in Reis–Thomson, §6 (v1, p. 21), keeping the multiplicative order and the orbit span conditions on the same element.

## Related results

- [Order of the root of a primitive polynomial](../root-order-of.md), for primitivity expressed using the distinguished root of a primitive polynomial.
- [Normal basis theorem](../../../../galois-theory/finite-galois-extensions/normal-basis-theorem.md), which concerns an orbit spanning the entire extension.
- [Self-dual normal bases of finite fields](https://github.com/facebookresearch/atlas-lean/blob/6400cacfe2713f20e17baf47e8326671c3256742/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/self-dual-normal-bases-of-finite-fields/README.md), which additionally concern the trace pairing on a full orbit basis.

## Sources

- L. Reis and D. Thomson, [*Existence of primitive 1-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2018.02.002), *Finite Fields and Their Applications* **51** (2018), 238–269. Locators refer to the authors’ [arXiv:1710.06131v1](https://arxiv.org/pdf/1710.06131v1): Definition 1.1, p. 2, uses the notion of $k$-normality introduced by S. Huczynska, G. L. Mullen, D. Panario and D. Thomson, as recalled there. Theorem 1.3, p. 3, states both conclusions and is restated on p. 21; Corollary 4.6, p. 11, gives the quadratic case.
