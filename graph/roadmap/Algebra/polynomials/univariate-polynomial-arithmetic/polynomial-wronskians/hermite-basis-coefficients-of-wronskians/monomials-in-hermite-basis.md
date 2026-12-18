# Monomials in the probabilists’ Hermite basis

**Lemma (identity used in the proof of Lemma 3.1).** For every integer $m\ge 0$, the monomial $x^m$ has the expansion

$$
x^m=\sum_{j=0}^{\lfloor m/2\rfloor}\frac{m!}{2^j j!(m-2j)!}\,\mathrm{He}_{m-2j}(x).
$$

Here the $\mathrm{He}_a$ are the probabilists’ Hermite polynomials, normalized by the generating series $\sum_{a\ge 0}\mathrm{He}_a(x)t^a/a!=\exp(tx-t^2/2)$ in the formal variable $t$.

## Depends on

- [The probabilists’ Hermite polynomials](../../../../orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md) gives the polynomial family in the expansion.

## Sources

- Codruţ Grosu and Corina Grosu, [*The expansion of Wronskian Hermite polynomials in the Hermite basis*](https://doi.org/10.3842/SIGMA.2021.003), *SIGMA* **17** (2021), Paper 003, 14 pp. §3, proof of Lemma 3.1 (p. 6), the identity for $x^m$ immediately after the generating series, with a reference there to [22, Chapter 11, Section 110].
