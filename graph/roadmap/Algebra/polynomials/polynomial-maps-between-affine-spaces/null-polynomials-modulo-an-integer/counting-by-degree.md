# Counting polynomial functions using the factorial degrees

Fix an integer $n\geq 2$ and put $R=\mathbb Z/n\mathbb Z$. Let $G(R)$ be the set of functions $R\to R$ induced by polynomials in $R[x]$, and write $\Psi(n)=|G(R)|$.

For each positive integer $d$, let $s(d)$ be the least positive integer $r$ such that $d\mid r!$. Let $q$ be the least prime divisor of $n$. Write $\beta_1>\cdots>\beta_t$ for the distinct values of $s(\gcd(n,k!))$ that are at least $q$, as $k$ ranges over the positive integers. These factorial degrees satisfy $\beta_1=s(n)$. For $1\leq i\leq t$, set $g_i=\gcd(n,\beta_i!)$. Then

$$\Psi(n)=\frac{n^{\beta_1}}{\displaystyle\prod_{i=2}^{t}g_i^{\beta_{i-1}-\beta_i}}.$$

The product is $1$ when $t=1$.

Evaluation maps the additive group of polynomials with all coefficients in exponents $\beta_1$ and above equal to zero onto the additive group of $G(R)$. The domain has $n^{\beta_1}$ elements because its coefficients at exponents $0,\ldots,\beta_1-1$ can be chosen independently in $R$. Its kernel consists of the null polynomials with the same degree bound. Each evaluation fiber is a coset of that kernel, so dividing the domain size by the kernel size counts functions rather than formal polynomials.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)

## Proof depends on

- [Every polynomial function has a representative below the factorial threshold](bounded-polynomial-representatives.md)
- [Counting null polynomials below the factorial threshold](bounded-null-polynomial-count.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.3, Corollary 9 and its proof, p. 10. The quotient form uses $\beta_0=0$ and $\gcd(n,\beta_1!)=n$ in the source's product formula. The notation is from §1, equation (2), p. 3, and §2.2, equations (4)–(5), p. 7.
