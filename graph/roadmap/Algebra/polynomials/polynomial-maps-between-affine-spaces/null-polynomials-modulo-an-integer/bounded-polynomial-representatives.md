# Every polynomial function has a representative below the factorial threshold

Fix an integer $n\geq 2$, put $R=\mathbb Z/n\mathbb Z$, and let $s(n)$ be the least positive integer $k$ such that $n\mid k!$. For every polynomial function $f:R\to R$, there is a polynomial $r\in R[x]$ whose coefficient of $x^j$ is zero for every integer $j\geq s(n)$ and for which $r(a)=f(a)$ for every $a\in R$. The bound allows the zero polynomial.

Choose a polynomial $p\in R[x]$ inducing $f$. The monic polynomial

$$b(x)=\prod_{i=1}^{s(n)}(x+i)$$

vanishes on $R$. Since $b$ is monic, division with remainder is valid over $R$: it gives $p=ub+r$ with $u,r\in R[x]$ and with no nonzero coefficient in $r$ at exponents at least $s(n)$. Evaluating at any $a\in R$ gives $p(a)=r(a)$.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.1, proof of Theorem 2, pp. 4–5, for the monic null polynomial; §2.2, first division step in the proof of Theorem 8, p. 9; §2.3, proof of Corollary 9, p. 10, for the resulting surjectivity of bounded evaluation.
