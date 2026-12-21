# Counting irreducibles with zero trace and zero reciprocal trace

Fix a prime $p$, a positive integer $r$, and $q=p^r$. For $n\ge 2$, let $I$ count the monic irreducible polynomials of degree $n$ in $\mathbb F_q[X]$ whose coefficients at both $X^{n-1}$ and $X$ are zero. At $n=2$ these are the same coefficient. Such an irreducible has nonzero constant term, so vanishing of the linear coefficient is equivalent to vanishing of its reciprocal trace.

For every positive integer $m$, let $T_m(a)=\sum_{j=0}^{m-1}a^{q^j}$ be the trace from $\mathbb F_{q^m}$ to $\mathbb F_q$. Define

$$
F_q(m)=1+\#\{a\in\mathbb F_{q^m}^{\times}:T_m(a)=0\ \text{and}\ T_m(a^{-1})=0\}.
$$

The initial $1$ counts zero once; no reciprocal at zero is needed. For each positive divisor $d$ of $n$ not divisible by $p$, put

$$
C_d=\begin{cases}q^{n/(pd)},&p\mid n,\\0,&p\nmid n.\end{cases}
$$

**Theorem (Çakıroğlu–Yayla–Yılmaz).** With $\mu$ the integer Möbius function,

$$
nI=\sum_{\substack{d\mid n\\p\nmid d}}\mu(d)\bigl(F_q(n/d)-C_d\bigr).
$$

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the finite fields in the trace sum; the powers of the $q$-Frobenius give the conjugates over $\mathbb F_q$.
- [Monic irreducible polynomials](../../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md) gives the class of polynomials restricted here by their degree and two coefficients.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) supplies the weights of the positive divisors in the sum.

## Proof depends on

- By (1), replacing a monic irreducible with nonzero constant term by its $d$th power multiplies its trace and its reciprocal trace by $d$ in the coefficient field.
- Grouping elements by their minimal polynomial gives a contribution of $q^{n/p}$ when $p\mid n$ from elements of the subfield $\mathbb F_{q^{n/p}}$; for multiplicities prime to $p$ the two vanishing conditions still have to be imposed.
- After separating that subfield contribution, the [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md) applied to the part of the degree prime to $p$ recovers the count in exact degree.

## Expansion

Formalize the two counts separately and use inversion on the divisors prime to the characteristic to recover the degree-$n$ polynomial count from the element counts.

## Related results

- [Counting irreducibles with prescribed trace and subtrace](https://github.com/facebookresearch/atlas-lean/blob/aa6b5c08930454aa0b6d286d8369a5dd78bead3e/graph/roadmap/FieldTheory/finite-fields/fingerprinting-with-irreducible-polynomials/prescribed-trace-and-subtrace/counting-by-trace-and-subtrace.md) prescribes the coefficients at $X^{n-1}$ and $X^{n-2}$ in characteristic two; its second condition is a subtrace, not a reciprocal trace.

## Sources

- Yağmur Çakıroğlu, Oğuz Yayla and Emrah Sercan Yılmaz, [*The number of irreducible polynomials over finite fields with vanishing trace and reciprocal trace*](https://doi.org/10.1007/s10623-022-01088-2), *Designs, Codes and Cryptography* **90** (2022), no. 10, 2407–2417; Zbl 1508.11110. Locators for [arXiv:2005.09402v1](https://arxiv.org/pdf/2005.09402v1): polynomial and element conventions on pp. 2–3; (1) and Theorem 1 on p. 3; proof on pp. 3–4.
