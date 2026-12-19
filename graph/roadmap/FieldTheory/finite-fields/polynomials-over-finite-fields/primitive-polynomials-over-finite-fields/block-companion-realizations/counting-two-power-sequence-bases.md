# Counting ordered bases built from two power sequences

**Lemma (Ghorpade–Ram, Lemma 4.2).** Let $q$ be a prime power and $n\ge 1$ an integer. Let $\alpha\in E=\mathbb F_{q^{2n}}$ be a root of a monic irreducible polynomial of degree $2n$ over $\mathbb F_q$. The number of ordered pairs $(v_1,v_2)\in E^2$ for which

$$(v_1,v_2,\alpha v_1,\alpha v_2,\ldots,\alpha^{n-1}v_1,\alpha^{n-1}v_2)$$

is an ordered $\mathbb F_q$-basis of $E$ is $q^{2n-1}(q-1)(q^{2n}-1)$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)

## Proof depends on

- [Counting bounded-degree coprime polynomial pairs with monic denominator](counting-coprime-pairs-with-monic-denominator.md). For a nonzero first vector $v_1$, divide the list by $v_1$ and write $\beta=v_2/v_1$. Among nonzero $\beta\in E$, the ratios that cause dependence are precisely the values $A(\alpha)/B(\alpha)$ for nonzero polynomials $A,B\in\mathbb F_q[X]$ of degree less than $n$. Each such value has a coprime representative with monic denominator. Equality of two such values gives equality of the polynomial cross-products because their difference has degree at most $2n-2$, below the degree of the minimal polynomial of $\alpha$. Coprimality and the monic denominators then give uniqueness. Subtract the $q^{2n-1}-1$ forbidden values from the $q^{2n}-1$ nonzero ratios and multiply by the $q^{2n}-1$ choices for $v_1$ (Lemma 4.2, v1, pp. 5–6).

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1), Corollary 3.3, pp. 4–5, and Lemma 4.2 with proof, pp. 5–6.
