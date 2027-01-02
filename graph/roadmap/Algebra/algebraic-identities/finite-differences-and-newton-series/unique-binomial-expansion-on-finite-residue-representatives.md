# Unique binomial expansion on finite residue representatives

**Theorem (Cégielski–Grigorieff–Guessarian, Theorem 2.5).** Let $n,m\ge 1$ be integers and let $f:\mathbb Z/n\mathbb Z\to\mathbb Z/m\mathbb Z$ be any function. Write $[t]_r$ for the class of an integer $t$ modulo $r$. There is exactly one tuple $(a_0,\ldots,a_{n-1})$ in $(\mathbb Z/m\mathbb Z)^n$ such that

$$
f([x]_n)=\sum_{k=0}^{n-1} a_k\left[\binom{x}{k}\right]_m
\qquad (0\le x<n).
$$

Here $x$ ranges over the indicated integer representatives. Compute $\binom{x}{k}$ in the integers, with value zero for $k>x$, before reducing it modulo $m$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md), for the residue rings.
- [Binomial polynomial](../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md), evaluated at the chosen representatives with shift zero.

## Sources

- Patrick Cégielski, Serge Grigorieff and Irène Guessarian, [*Characterizing congruence preserving functions $\mathbb Z/n\mathbb Z\to\mathbb Z/m\mathbb Z$ via rational polynomials*](https://zbmath.org/1377.11005), *Integers* **16** (2016), Paper A50. [arXiv:1506.00133v1](https://arxiv.org/pdf/1506.00133v1), §2, Theorem 2.5 and Remark 2.6, p. 3.
