# Counting bounded null polynomials modulo a prime power

Let $p$ be prime and $m\geq 1$ an integer. Put $R=\mathbb Z/p^m\mathbb Z$, and let $S=s(p^m)$ be the least positive integer $a$ such that $p^m\mid a!$. For each integer $a\geq 0$, let $e_p(a)=v_p(a!)$ be the exponent of $p$ in $a!$. Let $N$ be the set of polynomials in $R[x]$ of degree strictly less than $S$ that evaluate to zero at every element of $R$, including the zero polynomial. Then

$$
|N|=p^{\displaystyle p\sum_{\substack{j\geq 1\,\text{integer}\\ pj<S}} e_p(pj)}.
$$

An empty sum is zero, so when $S=p$ the only member of $N$ is the zero polynomial.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Factorial degrees for a prime-power modulus](prime-power-factorial-degrees.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)

## Proof sketch

In the unique expansion of a null polynomial of degree less than $S$, the multiplier of the monic basic polynomial of degree $S$ is zero. For every remaining factorial degree $pj<S$, the next larger factorial degree is $p(j+1)$. The multiplier of the basic polynomial of degree $pj$ therefore has degree less than $p$.

The leading coefficient of that basic polynomial is $p^m/\gcd(p^m,(pj)!)=p^{m-e_p(pj)}$. Its multiplier has coefficients in $\mathbb Z/p^{e_p(pj)}\mathbb Z$ by the unique expansion theorem. There are $p$ coefficient slots, giving $p^{p e_p(pj)}$ choices. Every combination yields a null polynomial of degree less than $S$, and uniqueness prevents two choices from yielding the same polynomial. Multiplying the counts gives the formula.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, equations (5)–(6) and Theorem 8, and §2.3.1, proof of Proposition 11(ii), p. 12, the product counting null polynomials below $s(p^m)$.
