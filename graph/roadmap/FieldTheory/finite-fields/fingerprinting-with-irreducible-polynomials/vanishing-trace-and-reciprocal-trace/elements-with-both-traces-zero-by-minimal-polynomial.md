# Counting elements with both traces zero by their minimal polynomials

Fix a prime $p$, a positive integer $r$, and $q=p^r$. For every positive integer $m$, let $T_m(b)=\sum_{j=0}^{m-1}b^{q^j}$ be the trace from $\mathbb F_{q^m}$ to $\mathbb F_q$, let

$$
F_q(m)=1+\#\{a\in\mathbb F_{q^m}^{\times}:T_m(a)=0\ \text{and}\ T_m(a^{-1})=0\},
$$

and let $J(m)$ count the monic irreducible polynomials of degree $m$ in $\mathbb F_q[X]$ whose coefficients at $X^{m-1}$ and at $X$ are both zero. In particular $J(1)=0$, since a monic polynomial of degree $1$ has coefficient $1$ at $X$. Write $[S]$ for $1$ when the condition $S$ holds and $0$ otherwise. Then for every $n\ge1$,

$$
F_q(n)=[p\mid n]\,q^{n/p}+[p\nmid n]+\sum_{\substack{d\mid n\\p\nmid d}}\frac nd\,J\!\left(\frac nd\right),
$$

where $d$ runs over the positive divisors of $n$ not divisible by $p$.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md) supplies the fields $\mathbb F_{q^m}$ in the traces.
- [Monic irreducible polynomials](../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md) gives the polynomials counted by $J$.

## Proof depends on

- [Trace and reciprocal trace from the minimal polynomial](trace-and-reciprocal-trace-from-the-minimal-polynomial.md)
- [An irreducible of degree $d$ over $\mathbb{F}_q$ divides $X^{q^n} - X$ exactly when $d$ divides $n$](../../structure-of-finite-fields/irreducible-divides-x-pow-q-pow-n-sub-x-iff.md)
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../../structure-of-finite-fields/subfields-correspond-to-divisors.md)

## Expansion

- Prove that every nonzero element of $\mathbb F_{q^n}$ is a root of exactly one monic irreducible $P\ne X$ in $\mathbb F_q[X]$, that its degree $m$ divides $n$, and that each such $P$ has exactly $m$ roots in $\mathbb F_{q^n}$, using that $P$ [divides $X^{q^n}-X$](../../structure-of-finite-fields/irreducible-divides-x-pow-q-pow-n-sub-x-iff.md) (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).
- By [the trace and reciprocal trace from the minimal polynomial](trace-and-reciprocal-trace-from-the-minimal-polynomial.md), for a root $a$ of such a $P$ and $d=n/m$, both $T_n(a)$ and $T_n(a^{-1})$ vanish exactly when $d\,[X^{m-1}]P=0$ and $d\,[X]P=0$ in $\mathbb F_q$ (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).
- Prove that when $p$ divides $n/m$ both conditions hold, and that the roots of all such $P$, together with $0$, are the $q^{n/p}$ elements of the [subfield](../../structure-of-finite-fields/subfields-correspond-to-divisors.md) of $\mathbb F_{q^n}$ with $q^{n/p}$ elements, while no such $P$ exists when $p\nmid n$ (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).
- Prove that when $p\nmid n/m$ the conditions say that $[X^{m-1}]P=[X]P=0$, so these roots number $\sum_{d\mid n,\,p\nmid d}(n/d)\,J(n/d)$ (stated without proof in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).
- When $p\nmid n$, the element $0$, counted once in $F_q(n)$, is a root of none of these $P$, which gives the summand $[p\nmid n]$ (not covered in Çakıroğlu, Yayla and Yılmaz, 2020, arXiv:2005.09402v1, proof of Theorem 1, p. 3).

## Sources

- Yağmur Çakıroğlu, Oğuz Yayla and Emrah Sercan Yılmaz, [*The number of irreducible polynomials over finite fields with vanishing trace and reciprocal trace*](https://doi.org/10.1007/s10623-022-01088-2), *Designs, Codes and Cryptography* **90** (2022), no. 10, 2407–2417; Zbl 1508.11110. Locators for [arXiv:2005.09402v1](https://arxiv.org/pdf/2005.09402v1) (2020): the proof of Theorem 1 on p. 3.
