# No primitive 1-normal element in degree two

Let $q$ be a prime power and $F=\mathbb F_q\subset E=\mathbb F_{q^2}$. An element $x\in E^\times$ is *primitive* if its order $o(x)$ in $E^\times$ is $q^2-1$, and *1-normal* over $F$ if its Frobenius conjugates $x$ and $x^q$ span a subspace of codimension one in $E$, that is, of dimension $1$ over $F$. No element of $E^\times$ is both: there is no $x\in E^\times$ satisfying both

$$
o(x)=q^2-1\qquad\text{and}\qquad \dim_F\operatorname{span}_F\{x,x^q\}=1.
$$

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md) and [finite-dimensional vector spaces](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [The elements on Frobenius-stable lines form a cyclic group without primitive elements](cyclic-group-of-frobenius-stable-lines.md), for $n=2$

## Expansion

First compare the statement with the cited version of Reis and Thomson. If $x$ and $x^q$ span a space of dimension $1$, then $x^q\in Fx$, and the linked page applies.

## Related results

- [Existence of primitive 1-normal elements in degree at least three](existence-in-degree-at-least-three.md)

## Sources

- L. Reis and D. Thomson, [*Existence of primitive 1-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2018.02.002), *Finite Fields and Their Applications* **51** (2018), 238–269 (not read; unverified).
- Locators in [arXiv:1710.06131v1](https://arxiv.org/pdf/1710.06131v1): Definition 1.1, p. 2 (not read; unverified); Lemma 4.5 and Corollary 4.6, p. 11 (not read; unverified); Theorem 1.3, p. 3 and §6, p. 21 (not read; unverified).

The proof is derived here.
