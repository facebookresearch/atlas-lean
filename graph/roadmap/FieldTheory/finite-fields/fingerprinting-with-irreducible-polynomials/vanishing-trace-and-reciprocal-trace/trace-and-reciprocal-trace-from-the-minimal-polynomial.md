# Trace and reciprocal trace from the minimal polynomial

Fix a prime $p$, a positive integer $r$, and $q=p^r$. Let $n\ge1$, let $T_n(b)=\sum_{j=0}^{n-1}b^{q^j}$ be the trace from $\mathbb F_{q^n}$ to $\mathbb F_q$, and let $a\in\mathbb F_{q^n}$ be nonzero, with minimal polynomial $P$ over $\mathbb F_q$ of degree $m$; here $m$ divides $n$. Write $[X^j]P$ for the coefficient of $X^j$ in $P$. Then, with the integer $n/m$ read in $\mathbb F_q$,

$$
T_n(a)=-\frac nm\,[X^{m-1}]P
\qquad\text{and}\qquad
T_n(a^{-1})=-\frac nm\,\frac{[X]P}{P(0)}.
$$

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md) supplies the field $\mathbb F_{q^n}$ and its subfield $\mathbb F_q$.
- [Minimal polynomial of an algebraic element](../../../extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md) defines $P$.
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../../structure-of-finite-fields/subfields-correspond-to-divisors.md) gives that $m$ divides $n$, since $\mathbb F_q(a)$ is a subfield with $q^m$ elements.

## Expansion

- Prove that $\prod_{i=0}^{n-1}\bigl(X-a^{q^i}\bigr)=P^{n/m}$ (used without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).
- Prove that in $\prod_{i=0}^{n-1}\bigl(X-a^{q^i}\bigr)$ the coefficient of $X^{n-1}$ is $-T_n(a)$, and that the coefficient of $X$ divided by the constant term is $-T_n(a^{-1})$ (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, §2, p. 2).
- Prove that for every monic $Q\in\mathbb F_q[X]$ of degree $m$ with $Q(0)\ne0$ and every integer $d\ge1$, the coefficient of $X^{dm-1}$ in $Q^d$ is $d\,[X^{m-1}]Q$, and $[X]Q^d/Q^d(0)=d\,[X]Q/Q(0)$ (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, (1), p. 3).

## Sources

- Yağmur Çakıroğlu, Oğuz Yayla and Emrah Sercan Yılmaz, [*The number of irreducible polynomials over finite fields with vanishing trace and reciprocal trace*](https://doi.org/10.1007/s10623-022-01088-2), *Designs, Codes and Cryptography* **90** (2022), no. 10, 2407–2417; Zbl 1508.11110. Locators for [arXiv:2005.09402v1](https://arxiv.org/pdf/2005.09402v1) (2020): the characteristic polynomial, trace and reciprocal trace of an element on p. 2; (1) and the proof of Theorem 1 on p. 3.
