# Field sizes admitting four consecutive multiplicative generators

Let $p$ be prime, let $n\ge 1$, and put $q=p^n$. An element of $\mathbb F_q$ is *primitive* if it generates $\mathbb F_q^\times$, equivalently if it is nonzero and has multiplicative order $q-1$.

There exists $a\in\mathbb F_q$ such that $a,\ a+1,\ a+2,\ a+3$ are four distinct primitive elements if and only if $p\ge 5$ and $q\notin E$, where

$$
\begin{aligned}
E=\{&5,7,11,13,17,19,23,25,29,31,\\
    &41,43,61,67,71,73,79,113,121,169,\\
    &181,199,337,361,397,529,571,1093,1381,2401\}.
\end{aligned}
$$

The increments denote addition of the field unit, so in characteristics two and three the four displayed terms cannot be distinct. The entries in $E$ are field sizes, not just characteristics.

## Depends on


- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the field of size $q$ and characteristic $p$.
- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) applies to $\mathbb F_q^\times$; [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) gives the order used in the definition of primitive.
- [Explicit exception set for four consecutive generators](four-generator-exception-set.md)

## Proof depends on

- The [finite range for exceptions](finite-range.md) bounds both $q$ and the number of distinct prime factors of $q-1$ in characteristic at least five.
- The [prime-divisor sieve](prime-divisor-sieve.md) and the [sharper sieve for $q\equiv3\pmod4$](sharper-sieve.md) apply with run length four. The second uses an even divisor of $q-1$.
- [Powers equal to the identity](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md) relate the power tests on nonzero elements in prime fields to multiplicative order.
- [Primitive polynomials via primitive roots of unity](../iff-is-primitive-root.md) and [the order of the distinguished root](../root-order-of.md) give the generator used in the polynomial quotient for extension fields.
- [Characteristics two and three exclude four distinct consecutive generators](four-term-characteristic-obstruction.md)
- [Congruence-dependent cutoff for the consecutive-generator sieve](consecutive-generator-sieve-cutoff.md)
- [Four consecutive multiplicative generators modulo 244378083595494144903727940821](four-generators-in-prime-field.md)

## Expansion

Verify that no field of any size in $E$ contains four distinct consecutive primitive elements. Establish existence for every $q=p^n$ with $p\ge 5$ and $q\notin E$. The sieve cutoff is defined; the existence proof still requires the earlier size and prime-divisor bounds, the implications in Lemmas 2.1 and 2.2, and a proof that the prime-divisor tree covers all candidates. One prime-field candidate has an explicit witness; the remaining prime-field and proper extension-field checks still need to be justified. Cover also the cases where $q-1$ has fewer than three distinct prime divisors: Table 3.1 (Jarso and Trudgian, p. 6) starts at three.

## Related results

- [Three consecutive primitive elements in a finite field](../three-consecutive-primitive-elements.md) treats a run of length three and has a different exceptional set.

## Sources

- Tamiru Jarso and Tim Trudgian, [*Four consecutive primitive elements in a finite field*](https://doi.org/10.1090/mcom/3716), *Mathematics of Computation* **91** (2022), no. 335, 1521–1532. Locators for [arXiv:2109.11691v1](https://arxiv.org/abs/2109.11691v1): definition of primitive, p. 1; Theorem 1.1 and the prime-field test, p. 2; polynomial representation, §2.1, p. 3; sieve criteria and range, §2.2, p. 4; computational proof, §3, pp. 4–12.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsPrimitiveRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L60-L65) and [`IsPrimitiveRoot.iff_orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean#L231-L232) for the relation to multiplicative order; [`orderOf_eq_of_pow_and_pow_div_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L341-L345) for certifying an order by power tests.
