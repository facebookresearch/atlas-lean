# Extracting one bounded block from a null polynomial

Fix an integer $n\ge 2$ and let $R=\mathbb{Z}/n\mathbb{Z}$. Let $\beta_1>\cdots>\beta_t$ be the descending factorial degrees for $n$. For any index $2\le i\le t$, put $m_i=\gcd(n,\beta_i!)$ and $\alpha_i=n/m_i$. Write $P_i=\prod_{j=1}^{\beta_i}(X+j)$ in $\mathbb{Z}[X]$ and let $b_i$ be the reduction of $\alpha_iP_i$ in $R[X]$.

If $f\in R[X]$ vanishes at every element of $R$ and $\deg f<\beta_{i-1}$, then there is exactly one pair $(Q,r)$ with $Q\in(\mathbb{Z}/m_i\mathbb{Z})[X]$ and $r\in R[X]$ such that

$$f=Qb_i+r,\qquad \deg Q<\beta_{i-1}-\beta_i,\qquad \deg r<\beta_i.$$

The product $Qb_i$ means the reduction modulo $n$ of $\alpha_i\widetilde QP_i$ for any integer coefficient lift $\widetilde Q$ of $Q$. The remainder $r$ is null. Each strict degree bound allows the zero polynomial.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Scaled lifts identify polynomial multiplier classes](scaled-multiplier-lifts.md)

## Proof depends on

- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Scaled lifts identify polynomial multiplier classes](scaled-multiplier-lifts.md)

## Proof sketch

Set $D=\beta_{i-1}-1$. Regard $f$ as a polynomial of degree at most $D$, padding its coefficient list with zeros if needed. Vanishing on the consecutive residues represented by $0,\ldots,D$ implies that $D!$ annihilates every coefficient. Since $\gcd(n,D!)=m_i$, every coefficient belongs to $\alpha_i R$.

Take the unique preimage $H$ of $f$ under the scaled lift $\lambda_i$ and divide it by the monic reduction of $P_i$ modulo $m_i$. The quotient is $Q$, and the scaled lift of the remainder is $r$. The lift preserves the degree of each nonzero polynomial, so monic division gives the stated bounds. Subtraction of the null polynomial $Qb_i$ from $f$ makes $r$ null. For uniqueness, a nonzero difference between two quotients would give a scaled product of degree at least $\beta_i$, which cannot equal a difference of two remainders of degree less than $\beta_i$.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv v2, §2.1, Theorem 5, and §2.2, Remark 7 and the proof of Theorem 8, pp. 9–10, especially the induction step after the first monic division.
