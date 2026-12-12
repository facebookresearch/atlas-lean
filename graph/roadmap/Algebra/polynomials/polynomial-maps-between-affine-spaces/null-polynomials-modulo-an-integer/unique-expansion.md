# Unique expansion of a null polynomial in the basic null polynomials

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Use the decreasing degrees $\beta_i$, the scalars $\alpha_i=n/\gcd(n,\beta_i!)$, and the associated basic null polynomials $b_i$. Every null polynomial $f\in R[X]$ has exactly one expression

$$f=\sum_{i=1}^{t} Q_i b_i$$

with the following conventions. The coefficients of $Q_i$ are taken modulo $n/\alpha_i$. In the displayed equality in $R[X]$, lift those coefficients to integers before multiplying by $b_i$; the factor $\alpha_i$ makes the product independent of the lifts. For $i>1$ only powers of $X$ strictly below $\beta_{i-1}-\beta_i$ may occur in $Q_i$. The first multiplier $Q_1\in R[X]$ is the quotient on division by the monic $b_1$. Thus it is zero when $f=0$ or $\deg f<\beta_1$, and has degree $\deg f-\beta_1$ when $f\ne0$ and $\deg f\geq\beta_1$. Uniqueness is for the indicated coefficient classes, not for the integer lifts.

## Depends on

- [Basic null polynomials from consecutive linear factors](basic-null-polynomials.md)
- [The factorial degree sequence of a modulus](factorial-degrees.md)
- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/quotient-ring.md)

## Proof depends on

- [Basic null polynomials from consecutive linear factors](basic-null-polynomials.md)
- [Vanishing on consecutive residues annihilates every coefficient after factorial scaling](consecutive-residues.md)
- [The factorial degree sequence of a modulus](factorial-degrees.md)

## Expansion

Existence uses monic division followed by successive division of the remaining coefficients by the prescribed integer factors. Uniqueness uses the highest nonmatching coefficient in the first differing block.

## Related results

- [A finite generating set from factorial valuations at every exponent](https://github.com/facebookresearch/atlas-lean/blob/bc8b37a809b87aeb701b219a989a5bff56a592bd/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/prime-power-fixed-divisors-of-integer-polynomial/factorial-cutoff.md)

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.2, Theorem 8 and proof, pp. 9–10, with the multipliers of (5)–(6), p. 7. The proof first takes the monic division quotient; the degree formula is for a nonzero quotient.
