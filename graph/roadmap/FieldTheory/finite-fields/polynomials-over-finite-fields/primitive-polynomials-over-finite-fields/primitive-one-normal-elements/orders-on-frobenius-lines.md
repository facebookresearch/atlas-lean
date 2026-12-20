# Multiplicative orders on Frobenius-stable lines

Let $q$ be a prime power and $n\ge 2$ an integer. Put $F=\mathbb F_q\subset E=\mathbb F_{q^n}$ and $d=\gcd(n,q-1)$.
For $x\in E^\times$, let $o(x)$ denote its order in the multiplicative group $E^\times$.
The following three conditions are equivalent:

- The line $Fx$ is stable under $y\mapsto y^q$, that is, $x^q\in Fx$.
- $x^{q-1}$ belongs to $F^\times$ and has order dividing $d$.
- $o(x)$ divides $(q-1)d$.

The elements satisfying these conditions form a cyclic subgroup of $E^\times$ of order exactly $(q-1)d$. None has order $q^n-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Cyclic groups](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [The field equation in a finite field](../../../structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)
- [Lagrange's theorem](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [Cyclicity of finite subgroups of the units of a domain](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)

## Expansion

Distinguish the order of the scalar acting on the line from the order of its spanning vector in $E^\times$. Include $q=2$, where the only scalar is $1$.

## Sources

Derived here, using the order and cyclic group conventions of the ATLAS pages linked above.
