# Counting bounded-degree coprime polynomial pairs with monic denominator

**Lemma (Ghorpade–Ram, Corollary 3.3).** Let $q$ be a prime power, let $\mathbb F_q$ be the field of $q$ elements, and let $n\ge 1$ be an integer. The number of ordered pairs $(A,B)$ of nonzero polynomials in $\mathbb F_q[X]$ such that $\deg A,\deg B<n$, $A$ and $B$ have no common nonconstant divisor, and $B$ is monic is $q^{2n-1}-1$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)

## Proof depends on

- Proposition 3.2 for two polynomials (v1, p. 4) counts $(q^{2n-1}+1)(q-1)$ coprime pairs before excluding zero entries. Remove the $2(q-1)$ pairs with one zero entry and one nonzero constant. In each class of $q-1$ simultaneous nonzero scalar multiples of a remaining pair, exactly one has a monic second entry (Corollary 3.3, v1, p. 5).

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1), §3, Proposition 3.2, p. 4, and Corollary 3.3 with proof, pp. 4–5.
