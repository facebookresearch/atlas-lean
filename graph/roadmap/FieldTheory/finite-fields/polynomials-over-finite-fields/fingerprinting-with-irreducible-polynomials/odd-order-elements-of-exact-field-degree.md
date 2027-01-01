# Möbius inversion for odd-order elements of exact field degree

**Lemma (Ballot, proof of Theorem 4.3, p. 49).** Let $q$ be an odd prime power. For each integer $k\ge 1$, let $F_k$ count the elements of odd order in $\mathbb F_{q^k}^{\times}$, and let $G_k$ count those elements $\alpha$ among them for which $[\mathbb F_q(\alpha):\mathbb F_q]=k$. If $\mu$ is the arithmetic Möbius function, then for every integer $n\ge 1$,

$$G_n=\sum_{d\mid n}\mu(d)F_{n/d}.$$

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md), applied to $F_n=\sum_{d\mid n}G_d$, the partition of the odd-order elements by degree over $\mathbb F_q$.

## Sources

- Christian Ballot, [*Counting monic irreducible polynomials $P$ in $\mathbb F_q[X]$ for which order of $X$ (mod $P$) is odd*](https://doi.org/10.5802/jtnb.572), *Journal de Théorie des Nombres de Bordeaux* **19** (2007), no. 1, 41–58. Section 4, pp. 48–49, for the two counts; proof of Theorem 4.3, p. 49, for the divisor sum and its inversion.
