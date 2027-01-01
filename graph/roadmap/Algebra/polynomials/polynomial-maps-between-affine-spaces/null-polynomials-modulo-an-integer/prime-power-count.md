# Counting polynomial functions modulo a prime power

Let $p$ be prime and $m\geq 1$ an integer. For an integer $n\geq 2$, let $\Psi(n)$ be the number of functions from $\mathbb Z/n\mathbb Z$ to itself that are represented by a polynomial in one variable over $\mathbb Z/n\mathbb Z$. For each integer $k\geq 1$, let $s(p^k)$ be the least positive integer $j$ such that $p^k\mid j!$. Then

$$
\Psi(p^m)=p^{\displaystyle\sum_{k=1}^{m}s(p^k)}.
$$

If two levels have the same threshold, that threshold still contributes once for each level.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Counting polynomial functions using the factorial degrees](counting-by-degree.md)
- [Factorial degrees for a prime-power modulus](prime-power-factorial-degrees.md)
- [Counting bounded null polynomials modulo a prime power](prime-power-bounded-null-count.md)
- [Factorial valuation deficits sum to the prime-power thresholds](prime-power-threshold-sum.md)

## Proof sketch

Set $S=s(p^m)$, and write $S=pL$ with $L$ a positive integer. The bounded-degree counting argument gives every polynomial function a representative of degree less than $S$ by taking the remainder modulo a monic null polynomial of degree $S$. Evaluation on these representatives is an additive homomorphism whose kernel is the set of null polynomials of degree less than $S$. Thus each function has the same number of representatives in this degree range, namely the size of that kernel.

There are $p^{mS}$ polynomials of degree less than $S$, since there are $S$ freely chosen coefficients. Write $e_p(a)=v_p(a!)$ for the exponent of $p$ in $a!$ for each integer $a\geq 0$. Dividing by the bounded null-polynomial count gives the following exponent of $p$ in $\Psi(p^m)$:

$$
 mS-p\sum_{j=1}^{L-1}e_p(pj)=p\sum_{j=0}^{L-1}\bigl(m-e_p(pj)\bigr),
$$

where the first sum is zero if $L=1$ and $e_p(0)=0$. The factorial valuation deficit identity turns the right-hand side into $\sum_{k=1}^{m}s(p^k)$.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134; arXiv:2106.11788v2, §2.3.1, Proposition 11(ii), p. 11, and its proof and equation (8), p. 12.
