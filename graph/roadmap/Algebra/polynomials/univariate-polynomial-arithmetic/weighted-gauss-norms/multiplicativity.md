# Multiplicativity of the weighted polynomial Gauss norm

Let $R$ be a ring with identity, not necessarily commutative, and let $v:R\to\mathbb R$ be a non-Archimedean absolute value: it is nonnegative, vanishes precisely at zero, is multiplicative, and satisfies $v(x+y)\le\max\{v(x),v(y)\}$. Fix any real $c>0$. The Gauss norm $G_c$ of a polynomial is the maximum of $v(a_i)c^i$ over its nonzero coefficients $a_i$, with value zero on the zero polynomial. Then for every $p,q\in R[X]$,

$$
G_c(pq)=G_c(p)G_c(q).
$$

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, Proposition 2.2.3, p. 15, for multiplicativity at positive radius in the valued-field setting, restricted to polynomials.
- Robert L. Benedetto, [*Non-Archimedean Dynamics in Dimension One: Lecture Notes*](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf), 2010 Arizona Winter School, March 9 version, Proposition 3.21(iii) and (6), p. 23; the declaration needs neither a field of coefficients nor completeness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L277 "Polynomial.gaussNorm_mul").
