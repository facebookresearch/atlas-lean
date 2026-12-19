# Ordered bases giving the same two-by-two block companion matrix

**Lemma (Ghorpade–Ram, Lemma 4.3).** Let $q$ be a prime power and $n\ge 1$ an integer. Fix a monic irreducible $f\in\mathbb F_q[X]$ of degree $2n$ and a root $\alpha$ of $f$ in $E=\mathbb F_{q^{2n}}$. Suppose $T$ is the matrix of multiplication by $\alpha$ in one ordered $\mathbb F_q$-basis of $E$ of the form

$$(v_1,v_2,\alpha v_1,\alpha v_2,\ldots,\alpha^{n-1}v_1,\alpha^{n-1}v_2),$$

with $v_1,v_2\in E$. Exactly $q^{2n}-1$ ordered bases of this form, including the given one, represent multiplication by $\alpha$ by the same matrix $T$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)

## Proof depends on

- [Centralizer of a subset of a group](../../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md). Relative to the given basis, the changes of basis preserving $T$ are exactly the invertible matrices commuting with $T$. Since multiplication by $\alpha$ is cyclic with minimal polynomial $f$, its commuting algebra consists of polynomials in $T$ and is isomorphic to $\mathbb F_q[X]/(f)$. This is a field with $q^{2n}-1$ nonzero elements, all invertible (Lemma 4.3, v1, p. 6).
- [Ordered-basis characterization of the two-by-two block companion fiber](ordered-basis-characterization.md). By Lemma 4.1 (v1, p. 5), every change of basis preserving $T$ gives a basis of the stated form.

## Sources

- Sudhir R. Ghorpade and Samrith Ram, [*Block companion Singer cycles, primitive recursive vector sequences, and coprime polynomial pairs over finite fields*](https://doi.org/10.1016/j.ffa.2011.02.008), *Finite Fields and Their Applications* 17 (2011), no. 5, 461–472. [arXiv:1102.5335v1](https://arxiv.org/abs/1102.5335v1), Lemma 4.1, p. 5, and Lemma 4.3 with proof, p. 6.
