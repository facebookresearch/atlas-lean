# The elements on Frobenius-stable lines form a cyclic group without primitive elements

Let $q$ be a prime power and $n\ge 2$ an integer. Put $F=\mathbb F_q\subset E=\mathbb F_{q^n}$ and $d=\gcd(n,q-1)$. The number $(q-1)d$ divides $q^n-1$, and the elements $x\in E^\times$ with $x^q\in Fx$ form a cyclic subgroup of $E^\times$ of order exactly $(q-1)d$. None of them is primitive: no $x\in E^\times$ with $x^q\in Fx$ has order $q^n-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Cyclic groups](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Orders of elements on Frobenius-stable lines](orders-of-elements-on-frobenius-stable-lines.md)
- [Cyclicity of finite subgroups of the units of a domain](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for $E^\times$ and its subgroup
- [Counting solutions of $x^b = 1$ in a cyclic group](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/card-pow-eq-one-zmod.md), for the solutions of $x^{(q-1)d}=1$ in $E^\times$
- [Powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Expansion

First compare the statement with the cited version of Reis and Thomson. The proof counts the solutions of $x^{(q-1)d}=1$ in the cyclic group $E^\times$ and compares $(q-1)d$ with $q^n-1$.

## Sources

- L. Reis and D. Thomson, [*Existence of primitive 1-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2018.02.002), *Finite Fields and Their Applications* **51** (2018), 238–269 (not read; unverified), in the version [arXiv:1710.06131v1](https://arxiv.org/pdf/1710.06131v1): Lemma 4.5 and Corollary 4.6, p. 11 (not read; unverified), for the quadratic obstruction, to which this page is applied.

The description of the subgroup and its order are derived here.
