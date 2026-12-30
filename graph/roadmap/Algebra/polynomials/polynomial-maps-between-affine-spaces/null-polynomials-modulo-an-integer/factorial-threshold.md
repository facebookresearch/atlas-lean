# Least degree of a monic null polynomial

Let $n\ge 2$ be an integer and let $R=\mathbb Z/n\mathbb Z$. For an integer $z$, write $\overline z$ for its class in $R$. Define the Smarandache function at $n$ by

$$s(n)=\min\{k\in\mathbb Z:k\ge 1\text{ and }n\mid k!\}.$$

This minimum exists because $n\mid n!$. A polynomial in $R[X]$ is null if it evaluates to zero at every element of $R$, and it is monic if its leading coefficient is $1$.

The least degree of a monic null polynomial in $R[X]$ is $s(n)$. A monic null polynomial attaining this degree is

$$Q_n(X)=\prod_{i=1}^{s(n)}(X+\overline i).$$

Equivalently, $s(n)$ is the least positive integer $m$ for which there exists a polynomial $P\in R[X]$ of degree strictly less than $m$ such that $P(a)=a^m$ for every $a\in R$. Here the zero polynomial has degree $-\infty$.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Rising factorial values are divisible by the length factorial](rising-factorial-divisibility.md)
- [Alternating evaluations extract a factorial-scaled coefficient](alternating-evaluations-coefficient.md)

## Proof

The factors of $Q_n$ are monic of degree one, so $Q_n$ is monic of degree $s(n)$. For any $a\in R$, choose its integer representative $x$ with $0\le x<n$. The product $\prod_{i=1}^{s(n)}(x+i)$ is an integer multiple of $s(n)!$, hence of $n$. Its reduction in $R$ is $Q_n(a)=0$.

Conversely, let $Q\in R[X]$ be a monic null polynomial of degree $m$. Since the constant polynomial $1$ is not null, $m\ge 1$. The alternating evaluation sum of order $m$ vanishes because each evaluation of $Q$ vanishes. The sum is also $\overline{m!}$ times the coefficient of $X^m$, which is $1$. Thus $n\mid m!$ and $m\ge s(n)$.

A lower-degree representative $P$ of the power function $a\mapsto a^m$ gives the monic null polynomial $X^m-P$. Conversely, if $Q$ is monic and null of degree $m$, then $X^m-Q$ has degree less than $m$ and represents that power function.

## Related results

- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134. In arXiv:2106.11788v2, §1, equations (1)–(2), p. 3, gives the two minima and the monic-null reformulation; §2.1, Theorem 2 and its proof, pp. 4–5, gives their equality and the explicit witness.
