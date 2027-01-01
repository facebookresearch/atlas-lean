# Counting block companion matrices with two-by-two blocks

Let $q$ be a prime power and $n\ge1$ an integer. Fix **one** monic irreducible polynomial $f\in\mathbb F_q[X]$ of degree $2n$. Use $(2,n)$-block companion matrices: the $n$ freely chosen $2\times2$ blocks form the last block column, there are identity blocks on the subdiagonal, and all remaining blocks are zero. For $n=1$ the single block is unconstrained.

The number of these matrices $T$ with $\det(XI_{2n}-T)=f$ is

$$q^{2n-1}(q-1).$$

For a fixed primitive $f$ the same number counts block companion Singer cycles with characteristic polynomial $f$: these matrices have multiplicative order $q^{2n}-1$.

Over all primitive polynomials of degree $2n$, the total number of $(2,n)$-block companion Singer cycles is

$$\frac{\varphi(q^{2n}-1)}{2n}\,q^{2n-1}(q-1).$$

Over all monic irreducible polynomials of degree $2n$, the total number of $(2,n)$-block companion matrices with irreducible characteristic polynomial is

$$\frac{1}{2n}\left(\sum_{d\mid 2n}\mu(2n/d)q^d\right)q^{2n-1}(q-1).$$

Here $\varphi$ is Euler’s totient function and $\mu$ is the arithmetic Möbius function. Each matrix is counted individually, not up to similarity.

## Depends on

- [Realizing a prescribed irreducible or primitive characteristic polynomial](characteristic-map.md)
- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Primitive polynomial over a finite field](../is-primitive-polynomial.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- Fix a root $\alpha$ in $E=\mathbb F_{q^{2n}}$. Lemma 4.1 identifies these matrices with matrices for multiplication by $\alpha$ in ordered bases $(v_1,v_2,\alpha v_1,\alpha v_2,\ldots,\alpha^{n-1}v_1,\alpha^{n-1}v_2)$ (v1, p. 5).
- Corollary 3.3 counts $q^{2n-1}-1$ coprime pairs of nonzero polynomials of degree less than $n$ with the denominator monic. Since $\alpha$ has minimal polynomial of degree $2n$, equality of two such fractions at $\alpha$ forces their cross-products to agree as polynomials; the coprime normalization gives the same pair. These forbidden fractions exclude exactly the ratios $v_2/v_1$ that fail the basis test for $v_1,v_2\ne0$. Lemma 4.2 obtains $(q^{2n}-1)q^{2n-1}(q-1)$ ordered bases (v1, pp. 4–6).
- [Centralizer of a subset of a group](../../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md), for the repetition in this count. By Lemma 4.3 each matrix occurs for $q^{2n}-1$ of the ordered bases: the cyclicity of multiplication by $\alpha$ identifies its invertible centralizer with the multiplicative group of $\mathbb F_q[T]\cong E$ (v1, p. 6).
- Ghorpade–Ram use the primitive/Singer criterion recalled in §2 and the two polynomial counts in (3) to sum the fixed-polynomial counts (v1, pp. 3, 6–7).
- [Counting bounded-degree coprime polynomial pairs with monic denominator](counting-coprime-pairs-with-monic-denominator.md)
- [Ordered-basis characterization of the two-by-two block companion fiber](ordered-basis-characterization.md)
- [Counting ordered bases built from two power sequences](counting-two-power-sequence-bases.md)
- [Ordered bases giving the same two-by-two block companion matrix](bases-per-block-companion-matrix.md)

## Expansion

Obtain the fixed irreducible fiber count from the coprime-pair count, the ordered-basis characterization and count, and the number of bases representing one matrix. To finish the expansion, supply the primitive/Singer criterion and the polynomial enumerations in §2, equation (3), p. 3, then use the disjoint-fiber argument in the proof of Theorem 4.4 (pp. 6–7) to distinguish the fixed primitive fiber from the two totals.

## Related results

- [Order of the root of a primitive polynomial](../root-order-of.md)

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. Locators in the authors’ [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1): Corollary 3.3, pp. 4–5; Lemmas 4.1–4.3 and Theorem 4.4 with its proof, pp. 5–7; (3) and the Ghorpade–Hasan–Kumari primitive/Singer criterion as recalled in §2, p. 3.
