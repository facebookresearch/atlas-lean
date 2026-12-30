# Factorial degrees for a prime-power modulus

Let $p$ be prime and $m\geq 1$ an integer. Put $n=p^m$. For an integer $d\geq 2$, let $s(d)$ be the least positive integer $b$ such that $d\mid b!$. The factorial degrees of $n$ are the distinct values $s(\gcd(n,a!))$ for positive integers $a$ with $\gcd(n,a!)>1$. Set $S=s(p^m)$. Then $p\mid S$, and the set of factorial degrees is

$$
\{pj: j\text{ is a positive integer and }pj\leq S\}.
$$

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)

## Proof sketch

In the factorial-gcd description of the degrees, the gcd here is $p^{\min(m,e_p(a))}$, where $e_p(a)=v_p(a!)$ is the exponent of $p$ in $a!$. The valuation is nondecreasing and increases from $(a-1)!$ to $a!$ precisely when $p\mid a$. In particular, the first index $S$ at which the valuation reaches or exceeds $m$ is a multiple of $p$.

For $a<S$ with $e_p(a)>0$, the first index with valuation at least $e_p(a)$ is the largest multiple of $p$ at most $a$: the valuation increased at that multiple and stayed constant from there through $a$. Therefore $s(\gcd(n,a!))$ is that multiple. Conversely, taking $a$ equal to any positive multiple of $p$ below $S$ gives that multiple as a factorial degree. For $a\geq S$ the gcd is $p^m$, giving the final degree $S$.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, equation (4), and §2.3.1, proof of Proposition 11(ii), p. 12, where the basic degrees below the top threshold are enumerated.
