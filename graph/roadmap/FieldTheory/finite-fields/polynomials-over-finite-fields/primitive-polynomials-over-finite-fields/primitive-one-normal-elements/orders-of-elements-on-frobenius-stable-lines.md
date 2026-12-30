# Orders of elements on Frobenius-stable lines

Let $q$ be a prime power and $n\ge 2$ an integer. Put $F=\mathbb F_q\subset E=\mathbb F_{q^n}$ and $d=\gcd(n,q-1)$. For $x\in E^\times$, let $o(x)$ denote its order in the multiplicative group $E^\times$. The following three conditions are equivalent:

1. The line $Fx$ is stable under $y\mapsto y^q$, that is, $x^q\in Fx$.
2. The element $x^{q-1}$, by which $y\mapsto y^q$ multiplies $x$, belongs to $F^\times$ and has order dividing $d$.
3. $o(x)$ divides $(q-1)d$.

For $q=2$ the only scalar in $F^\times$ is $1$, $d=1$, and the three conditions hold for $x=1$ only.

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [Order of a group element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [The relative Frobenius automorphism](../../../structure-of-finite-fields/frobenius-is-an-automorphism.md), whose fixed elements are those of $F$
- [The field equation in a finite field](../../../structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md), for $F$ and for $E$
- [Powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Expansion

First compare the statement with the cited version of Reis and Thomson. The proof distinguishes the order of the scalar $x^{q-1}$ that acts on the line from the order of the vector $x$ that spans it; the bound $d$ for the first comes from the exponents $q-1$ and $1+q+\cdots+q^{n-1}$ of the scalar.

## Sources

- L. Reis and D. Thomson, [*Existence of primitive 1-normal elements in finite fields*](https://doi.org/10.1016/j.ffa.2018.02.002), *Finite Fields and Their Applications* **51** (2018), 238–269 (not read; unverified), in the version [arXiv:1710.06131v1](https://arxiv.org/pdf/1710.06131v1): Lemma 4.5 and Corollary 4.6, p. 11 (not read; unverified), for the quadratic obstruction, to which this page is applied.

The equivalence of the three conditions is derived here.
