# Consecutive Halton blocks in prime-base boxes

Let $d\ge1$ be an integer and let $x_i$, $i\ge1$, be the Halton sequence with bases the first $d$ primes $p_1,\ldots,p_d$ in order. Choose integers $a_j\ge0$ and put $M=\prod_{j=1}^d p_j^{a_j}$. For every integer $h\ge0$ and all integers $0\le\ell_j<p_j^{a_j}$, exactly one index $h<i\le h+M$ satisfies

$$
x_i\in\prod_{j=1}^d\left[\frac{\ell_j}{p_j^{a_j}},\frac{\ell_j+1}{p_j^{a_j}}\right).
$$

An exponent zero specifies the full interval $[0,1)$, so one may impose a grid on just a subset of coordinates, including the empty subset. In dimension two the block length is $2^{a_1}3^{a_2}$ and the grid has $2^{a_1}$ columns and $3^{a_2}$ rows.

## Depends on

- [Halton sequence](halton-sequence.md)

## Proof depends on

- [Radical inverse in a grid interval](radical-inverse-cell.md)
- [Chinese remainder theorem for pairwise comaximal ideals, applied in the integers](../../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Sources

- A. B. Owen and Z. Pan, [*Gain coefficients for scrambled Halton points*](https://par.nsf.gov/servlets/purl/10513781), SIAM J. Numer. Anal. 62 (2024), §2.2, (2.1)–(2.2), pp. 1024–1025, including the paragraph after (2.2); §2.4, p. 1026, for digit congruences.
- H. Niederreiter, [*Random Number Generation and Quasi-Monte Carlo Methods*](https://doi.org/10.1137/1.9781611970081), CBMS-NSF 63, SIAM (1992), §3.1, proof of Theorem 3.6, p. 29 (not read; unverified).
