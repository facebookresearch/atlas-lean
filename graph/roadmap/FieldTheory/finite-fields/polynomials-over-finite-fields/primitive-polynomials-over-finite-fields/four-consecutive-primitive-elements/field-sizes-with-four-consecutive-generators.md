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


- As Jarso and Trudgian recall from Cohen, Oliveira e Silva and Trudgian (v1, pp. 2, 4), for characteristic at least five the earlier bound leaves only $q\le 3.29\times10^{32}$ with at most 23 distinct prime divisors of $q-1$ to consider.
- Lemma 2.1 (v1, p. 4) gives a sufficient inequality for a run of four using a divisor $e\mid q-1$ and the positive sieve parameter $1-4\sum_{\ell}1/\ell$, where the sum is over primes dividing $q-1$ but not $e$.
- Lemma 2.2 (v1, p. 4) sharpens the sieve inequality for $q\equiv3\pmod4$ when $e$ is even, reducing the range that requires a direct search.
- In the computation of §3 (v1, pp. 4–12), the authors use a prime-divisor tree to narrow the candidates, test multiplicative orders in prime fields, and search extension fields in a polynomial quotient using [Order of the root of a primitive polynomial](../root-order-of.md) to take powers of a generator.
- [Characteristics two and three exclude four distinct consecutive generators](four-term-characteristic-obstruction.md)
- [Congruence-dependent cutoff for the consecutive-generator sieve](consecutive-generator-sieve-cutoff.md)
- [Four consecutive multiplicative generators modulo 244378083595494144903727940821](four-generators-in-prime-field.md)

## Expansion

Verify that no field of any size in $E$ contains four distinct consecutive primitive elements. Establish existence for every $q=p^n$ with $p\ge 5$ and $q\notin E$. The sieve cutoff is defined; the existence proof still requires the earlier size and prime-divisor bounds, the implications in Lemmas 2.1 and 2.2, and a proof that the prime-divisor tree covers all candidates. One prime-field candidate has an explicit witness; the remaining prime-field and proper extension-field checks still need to be justified.

## Related results

- [Three consecutive primitive elements in a finite field](https://github.com/facebookresearch/atlas-lean/blob/82a60228a3e5f93f4597b3fb26c4b60d9bc98eb1/graph/roadmap/FieldTheory/finite-fields/primitive-polynomials-over-finite-fields/three-consecutive-primitive-elements.md) treats a run of length three and has a different exceptional set.

## Sources

- Tamiru Jarso and Tim Trudgian, [*Four consecutive primitive elements in a finite field*](https://doi.org/10.1090/mcom/3716), *Mathematics of Computation* **91** (2022), no. 335, 1521–1532. Locators for [arXiv:2109.11691v1](https://arxiv.org/abs/2109.11691v1): definition of primitive, p. 1; Theorem 1.1, p. 2; sieve criteria, p. 4; computational proof, §3, pp. 4–12.
