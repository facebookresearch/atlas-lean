# Convergence of the rounded monomial series

**Lemma (Lebl, §2.6, Exercise 2.6.19, p. 102).** Let $a=(a_1,\ldots,a_n)\in[0,\infty)^n$ and $b\in\mathbb R$. For each nonnegative integer $k$ and each $1\le j\le n$, let $m_j(k)=\lceil ka_j\rceil$, the least integer at least $ka_j$. The series of monomials

$$
\sum_{k=0}^{\infty} e^{-kb}\prod_{j=1}^n z_j^{m_j(k)}
$$

converges absolutely precisely at the points $z\in\mathbb C^n$ where $\prod_{j=1}^n |z_j|^{a_j}<e^b$, and diverges at every other point. In both expressions, a factor with exponent zero is $1$, including at a zero coordinate.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, Exercise 2.6.19, p. 102, for the convergence statement; Exercise 2.6.17, p. 102, for the zero-exponent convention.
