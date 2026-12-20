# Polynomial functions modulo ninety

For an integer $n\ge 2$, let $\Psi(n)$ denote the number of distinct functions from $\mathbb Z/n\mathbb Z$ to itself obtained by evaluating univariate polynomials over $\mathbb Z/n\mathbb Z$. Then

$$\Psi(90)=246\,037\,500.$$

## Proof

The factorial degrees and their multipliers are $(6,1)$, $(5,3)$, $(3,15)$, and $(2,45)$. In particular, the degree-six basic null polynomial is the monic polynomial $\prod_{i=1}^{6}(x+i)$. Dividing any polynomial over $\mathbb Z/90\mathbb Z$ by this polynomial gives a remainder of degree less than six (or zero) that induces the same function. There are $90^6$ such remainders, since each of the six coefficients can be chosen independently. Two remainders induce the same function exactly when their difference vanishes on every residue. The degree-bounded null count therefore gives

$$\Psi(90)=\frac{90^6}{30\cdot 6^2\cdot 2}=246\,037\,500.$$

For a second computation, use the pairwise coprime factorization $90=2\cdot 3^2\cdot 5$. For an integer $m\ge 2$, let $s(m)$ be the least nonnegative integer $k$ with $m\mid k!$. Here $s(2)=2$, $s(3)=3$, $s(9)=6$, and $s(5)=5$: a prime first divides the factorial at its own index, while $9$ divides $6!$ but not $5!$. Multiplicativity and the prime-power formula give

$$\Psi(90)=\Psi(2)\Psi(9)\Psi(5)=2^2\cdot 3^{3+6}\cdot 5^5=4\cdot19\,683\cdot3\,125=246\,037\,500.$$

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [Factorial degrees and multipliers modulo ninety](modulus-ninety-factorial-data.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Counting polynomial functions using the factorial degrees](counting-by-degree.md)
- [Counting null polynomials of degree less than six modulo ninety](modulus-ninety-bounded-null-count.md)
- [The number of polynomial functions is multiplicative in coprime moduli](coprime-moduli.md)
- [Counting polynomial functions modulo a prime power](prime-power-count.md)

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, Example 6, pp. 7–8, for the basic null polynomials; §2.3, Corollary 9 and Example 10, pp. 10–11, for the count; and §2.3.1, Proposition 11 and Example 12, p. 11, for the prime-power computation.
