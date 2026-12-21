# Three consecutive primitive elements in a finite field

Let $q$ be an odd prime power. An element of $\mathbb F_q$ is primitive if it generates the multiplicative group $\mathbb F_q^\times$, that is, if its multiplicative order is $q-1$.

There is a $g\in\mathbb F_q$ for which $g$, $g+1$ and $g+2$ are all primitive if and only if

$$
q\notin\{3,5,7,9,13,25,29,61,81,121,169\}.
$$

The increments are taken in the field: $g+2=(g+1)+1$.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md) supplies the finite field of the indicated prime-power size.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) and [A finite subgroup of the units of an integral domain is cyclic](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) identify the generators here as the nonzero elements of order $q-1$.

## Proof depends on

- The [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) give the weights in the multiplicative-character indicator for $e$-free elements in (2) and Lemma 1 (v1, pp. 2–3).
- Lemmas 2–3 and Theorems 3 and 5 use the Weil character-sum estimate and a sieve over the prime divisors of $q-1$ to reduce the case of three translates to finitely many field sizes (v1, pp. 3–6).
- Cohen, Oliveira e Silva and Trudgian supply the remaining finite verification in §5, using Algorithm 1 to enumerate candidates and reporting the tests in Table 2 (v1, pp. 7–9).

## Expansion

Formalize the equivalence in Theorem 1, including the finite verification that singles out the eleven exceptional orders.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://doi.org/10.1112/blms/bdv018), *Bulletin of the London Mathematical Society* **47** (2015), no. 3, 418–426. Locators for [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1): Theorem 1, p. 2; character counts and sieve, §§2–4, pp. 2–7; final verification, §5, p. 7, Algorithm 1, p. 8, and Table 2, p. 9.
