# The auxiliary resultant is one modulo eight

Let $F=X^n+\sum_{i\in S}X^i+1\in\mathbb Z[X]$ be the zero–one lift with odd $n$ and the allowed exponents. For $G=n(nF-XF')$ the integer resultant satisfies

$$R(F,G)\equiv1\pmod8.$$

This congruence uses the particular support of $F$ and the particular choice of $G$; it is not a congruence for every pair of monic polynomials.

## Depends on

- [The allowed exponents and the zero–one lift](allowed-exponents.md)
- [The coefficients that survive modulo eight](auxiliary-coefficients.md)

## Proof depends on

- [The coefficients that survive modulo eight](auxiliary-coefficients.md)
- [When only the diagonal contributes modulo eight](off-diagonal-products.md)

## Expansion

For odd $n\ge5$, the proof needs the padded Sylvester determinant with second degree slot $n-4$ and the full hypotheses (H1)–(H5) of Lemma 4.4. The pivot operations preserve those hypotheses and leave a diagonal block to which Lemma 4.1 applies. The smaller odd degrees must be treated directly, not by invoking the matrix lemma with a negative slot.

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §3, pp. 3–4, for the construction and congruence; §4, Lemma 4.1, p. 4, and Lemma 4.4, pp. 7–9, for the general matrix argument.
