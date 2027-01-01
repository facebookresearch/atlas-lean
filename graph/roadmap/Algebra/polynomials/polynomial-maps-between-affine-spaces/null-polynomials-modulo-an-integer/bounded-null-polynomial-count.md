# Counting null polynomials below the factorial threshold

Fix an integer $n\geq 2$ and put $R=\mathbb Z/n\mathbb Z$. For each positive integer $d$, let $s(d)$ be the least positive integer $r$ such that $d\mid r!$. Let $q$ be the least prime divisor of $n$, and let $\beta_1>\cdots>\beta_t$ be the distinct values of $s(\gcd(n,k!))$ that are at least $q$, as $k$ ranges over the positive integers. For $1\leq i\leq t$ set $g_i=\gcd(n,\beta_i!)$.

Let $N$ be the set of polynomials $p\in R[x]$ that vanish at every $a\in R$ and whose coefficients at every exponent $j\geq\beta_1$ are zero. Then

$$|N|=\prod_{i=2}^{t}g_i^{\beta_{i-1}-\beta_i}.$$

In particular, if $t=1$, the product is empty and $N$ consists only of the zero polynomial.

In the unique expansion in the basic null polynomials, the multiplier of the monic polynomial of degree $\beta_1$ is zero for every $p\in N$. For each $2\leq i\leq t$, the multiplier of the basic null polynomial of degree $\beta_i$ has coefficients in $\mathbb Z/g_i\mathbb Z$ and is determined by its coefficients at exponents $0,\ldots,\beta_{i-1}-\beta_i-1$. Conversely, every tuple of such multipliers gives an element of $N$: the summands vanish on $R$, and the summand indexed by $i$ has no nonzero term at exponent $\beta_{i-1}$ or above. The expansion is unique, so counting the independent coefficient choices gives the product.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)

## Proof depends on

- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)
- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, equation (2), p. 3; §2.2, equations (4)–(6), p. 7, and Theorem 8, pp. 9–10; §2.3, the count of $N(n)$ in the proof of Corollary 9, p. 10, with $g_i=n/\alpha_i$.
