# Wronskian of a family of monomials

Let $K$ be a field of characteristic zero, let $n\ge 1$, and take $f_i=a_iX^{d_i}$ in $K[X]$ for $1\le i\le n$, with $a_i\in K$ and $d_i$ nonnegative integers. Write $W(f_1,\ldots,f_n)$ for the determinant whose $i$th column consists of $f_i$ and its first $n-1$ ordinary formal derivatives, in order.

If the exponents are pairwise distinct, then

$$
W(f_1,\ldots,f_n)=
\left(\prod_{i=1}^n a_i\right)
\left(\prod_{1\le i<j\le n}(d_j-d_i)\right)
X^{\sum_{i=1}^n d_i-\binom{n}{2}}.
$$

The differences are taken in the given column order and viewed in $K$; the exponents need not be increasing. If two exponents coincide, the Wronskian is the zero polynomial.

## Depends on

- [Wronskian of a finite family of polynomials](polynomial-wronskian.md), for the determinant of ordinary formal derivatives. Its matrix convention is the transpose of the one above, with the same determinant.
- [Polynomials in one variable over a semiring](../polynomial-ring.md), here over $K$, for the monomials $a_iX^{d_i}$.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for characteristic zero and the embedding of the integers into $K$.

## Proof depends on

- [Comparing repeated ordinary differentiation with a Hasse derivative](../hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md) and [The Hasse derivative of a monomial](../hasse-derivatives-and-taylor-expansion/monomials.md), for the falling-factorial coefficients in the Wronskian matrix (Bostan–Dumas, arXiv v1, Lemma 1, p. 2).
- Bostan–Dumas, arXiv v1, pp. 2–3, use the Vandermonde determinant of the exponents, with factors $d_j-d_i$ for $i<j$. [Pan's theorem on generalized factorial matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde.md) gives the same determinant for step-one falling factorials at the distinct integer nodes over $\mathbb R$. For the ordinary Vandermonde determinant over $K$, the corresponding pinned Mathlib result is `Matrix.det_vandermonde`.

## Expansion

Formalize Lemma 1 with the monomials in their original order. Handle repeated exponents separately so that the polynomial identity never requires a negative power of $X$.

## Related results

- [An independent family of formal power series has a nonzero generalized Wronskian](https://github.com/facebookresearch/atlas-lean/blob/e6c748df337d38e2b3e299df2181e1f70cb59316/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/generalized-wronskians-of-formal-power-series/independence-gives-a-nonzero-wronskian.md) ([PR #42655](https://github.com/facebookresearch/atlas-lean/pull/42655)) concerns a choice of mixed derivatives in several variables, not the value of this ordinary determinant.

## Sources

- The classical formula as stated in Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *American Mathematical Monthly* **117** (2010), no. 8, 722–727. Locators refer to [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1): Lemma 1, p. 2, and its proof, pp. 2–3.
