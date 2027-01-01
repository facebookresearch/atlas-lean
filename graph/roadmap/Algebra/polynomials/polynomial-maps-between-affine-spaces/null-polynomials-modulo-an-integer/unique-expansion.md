# Unique expansion of a null polynomial in the basic null polynomials

Fix an integer $n\ge 2$ and let $R=\mathbb{Z}/n\mathbb{Z}$. For each positive integer $d$, let $s(d)$ be the least positive integer $k$ such that $d\mid k!$. Let $q(n)$ be the least prime divisor of $n$, and write $\beta_1>\cdots>\beta_t$ for the distinct values of $s(\gcd(n,k!))$ that are at least $q(n)$, as $k$ ranges over the positive integers. Thus $\beta_1=s(n)$ and $\beta_t=q(n)$.

For $1\le i\le t$, put $m_i=\gcd(n,\beta_i!)$, $\alpha_i=n/m_i$, and $R_i=\mathbb{Z}/m_i\mathbb{Z}$. Let $P_i=\prod_{j=1}^{\beta_i}(X+j)$ in $\mathbb{Z}[X]$, and let $b_i$ be the reduction of $\alpha_iP_i$ in $R[X]$. For $Q_i\in R_i[X]$, interpret $Q_i b_i$ by choosing integer lifts of the coefficients of $Q_i$, multiplying by $\alpha_iP_i$, and reducing modulo $n$. This product is independent of the lifts because $\alpha_i m_i=n$. A strict degree bound always includes the zero polynomial.

Every $f\in R[X]$ that vanishes at every element of $R$ admits exactly one tuple $(Q_1,\ldots,Q_t)$ with $Q_i\in R_i[X]$ such that

$$f=\sum_{i=1}^t Q_i b_i\quad\text{in }R[X],\qquad \deg Q_i<\beta_{i-1}-\beta_i\quad(2\le i\le t).$$

Here $Q_1\in R[X]$ is the quotient on division by the monic polynomial $b_1$. It is zero if $f=0$ or $\deg f<\beta_1$; otherwise $\deg Q_1=\deg f-\beta_1$. When $t=1$ there are no bounded blocks. Uniqueness is for the coefficient classes in each $R_i$, not for their integer lifts.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Consecutive-factor products attain the two least degrees for null polynomials](basic-null-polynomials.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Scaled lifts identify polynomial multiplier classes](scaled-multiplier-lifts.md)
- [Extracting one bounded block from a null polynomial](extract-basic-null-block.md)

## Proof sketch

Divide by the monic $b_1$. The remainder is null and has degree less than $\beta_1$. Extract the bounded blocks in order from $i=2$ through $i=t$, keeping a null remainder of degree less than $\beta_i$ after each step. The final remainder is zero because no nonzero null polynomial has degree less than $\beta_t$.

For uniqueness, subtract two expansions and take the first index $i$ where their multipliers differ. If the difference of those multipliers has degree $e$, its product with the monic reduction of $P_i$ in $R_i[X]$ has degree $e+\beta_i$. The scaled lift preserves that degree and has nonzero leading coefficient in $R$. Every later block $j>i$ has degree less than $\beta_{j-1}\le\beta_i$, so none can cancel that coefficient.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv v2, §2.2, Theorem 8 and proof, pp. 9–10, with (4)–(6) for the factorial degrees and basic polynomials.
