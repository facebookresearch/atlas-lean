# Consecutive-factor products attain the two least degrees for null polynomials

Fix an integer $n\geq 2$ and write $R=\mathbb Z/n\mathbb Z$. Let $p$ be the least prime divisor of $n$ and $s(n)$ the least positive integer $k$ such that $n\mid k!$. Write $\beta_1,\ldots,\beta_t$ for the factorial degrees of $n$ in decreasing order. For $1\leq i\leq t$ set

$$g_i=\gcd(n,\beta_i!),\qquad \alpha_i=n/g_i,\qquad b_i(X)=\alpha_i\prod_{j=1}^{\beta_i}(X+j)\in R[X].$$

Each $b_i$ vanishes at every element of $R$. The first polynomial $b_1$ is monic of degree $s(n)$. The last polynomial $b_t$ is nonzero in $R[X]$ and has degree $p$, the least degree among **all nonzero** null polynomials. It need not be monic.

## Depends on

- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)
- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [The product of $d$ consecutive nonnegative integers is divisible by $d!$](rising-product-divisibility.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)
- [When a factorial is coprime to a modulus](factorial-coprimality.md)
- [A residue is a unit exactly when its representative is coprime to the modulus](unit-residue-criterion.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §1, (2), p. 3, and §2.1, Theorem 2 and its monic product, pp. 4–5; §2.2, (4)–(6), p. 7, for the basic null polynomials, Example 6, pp. 7–8, for a nonmonic last polynomial, and the paragraph before Theorem 8, p. 9, for its minimal degree without the monicity restriction.
