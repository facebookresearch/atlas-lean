# Power freeness in the multiplicative group of a finite field

Let $q$ be a prime power, $n\ge1$, and $e$ a positive divisor of $q^n-1$. For $y\in\mathbb F_{q^n}^{\times}$, say that $y$ is **$e$-free** if $y=z^d$ with $z\in\mathbb F_{q^n}^{\times}$ and $d\mid e$ is possible only for $d=1$. The condition depends only on the distinct prime divisors of $e$. Taking $e=q^n-1$ tests whether $y$ is primitive, that is, whether its multiplicative order is $q^n-1$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Primitive polynomials via primitive roots of unity](../iff-is-primitive-root.md), for primitivity as full multiplicative order.

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)

## Expansion

Work in the cyclic multiplicative group, not the additive group. Write a nonzero element as a power of a generator and compare the primes dividing that exponent with the primes dividing $e$. Zero is not an $e$-free element.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §2, opening paragraph, p. 2 (and §1 for the meaning of primitive). Published in *Finite Fields and Their Applications* 84 (2022), 102094.
