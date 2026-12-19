# Ordered-basis characterization of the two-by-two block companion fiber

**Lemma (Ghorpade–Ram, Lemma 4.1).** Let $q$ be a prime power and $n\ge 1$ an integer. Fix a monic irreducible $f\in\mathbb F_q[X]$ of degree $2n$ and a root $\alpha$ of $f$ in $E=\mathbb F_{q^{2n}}$. A $2n\times 2n$ matrix $T$ over $\mathbb F_q$ is a $(2,n)$-block companion matrix with characteristic polynomial $f$ if and only if it represents the $\mathbb F_q$-linear map $x\mapsto\alpha x$ on $E$ in an ordered $\mathbb F_q$-basis of the form

$$(v_1,v_2,\alpha v_1,\alpha v_2,\ldots,\alpha^{n-1}v_1,\alpha^{n-1}v_2),$$

where $v_1,v_2\in E$. Here the block pattern uses $2\times 2$ identity blocks on the subdiagonal, leaves the last block column unrestricted, and has zero blocks everywhere else.

## Depends on

- [Realizing a prescribed irreducible or primitive characteristic polynomial](characteristic-map.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)

## Proof depends on

- In the power basis $1,\alpha,\ldots,\alpha^{2n-1}$, multiplication by $\alpha$ has the ordinary companion matrix of $f$. A matrix with irreducible characteristic polynomial $f$ has the same invariant factors as that companion matrix, so it represents the same map in some basis. The first $n-1$ block columns force the successive basis pairs to be obtained by multiplication by $\alpha$. Conversely, a basis of the displayed form forces those block columns, and similarity to the ordinary companion matrix gives characteristic polynomial $f$ (Lemma 4.1, v1, p. 5).

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1), §2, p. 3, for the characteristic map; §4, Lemma 4.1 with proof, p. 5.
