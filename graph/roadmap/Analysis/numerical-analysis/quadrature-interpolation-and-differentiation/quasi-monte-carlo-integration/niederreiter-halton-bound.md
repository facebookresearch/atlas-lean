# Niederreiter’s discrepancy bound and the van der Corput case

Let $d\ge1$ be an integer and take pairwise coprime integers $b_1,\ldots,b_d\ge2$. For each integer $n\ge1$, the normalized star discrepancy $D_n^*$ of the first $n$ Halton points, starting with the origin, satisfies

$$
nD_n^*<d+\prod_{j=1}^d\left(\frac{(b_j-1)\log n}{2\log b_j}+\frac{b_j+1}{2}\right).
$$

In dimension one this is the bound for the van der Corput sequence in any integer base $b\ge2$:

$$
nD_n^*<1+\frac{(b-1)\log n}{2\log b}+\frac{b+1}{2}.
$$

The logarithms are natural.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Van der Corput sequence](van-der-corput-sequence.md)
- [Star discrepancy and uniform distribution](star-discrepancy.md)

## Proof depends on

- [Radical inverse in a grid interval](radical-inverse-cell.md)
- [Chinese remainder theorem for pairwise comaximal ideals, applied in the integers](../../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Expansion

Separate the one-dimensional digit estimate from the induction for pairwise coprime bases. Specify the count for complete blocks and the bound on the incomplete block at each stage.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, [*From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules*](https://arxiv.org/pdf/1506.03764v1), Indag. Math. 26 (2015), 760–822, author version v1, §4.2, Definition 12 and Theorem 46, p. 51, including dimension one.
- H. Niederreiter, [*Random Number Generation and Quasi-Monte Carlo Methods*](https://doi.org/10.1137/1.9781611970081), CBMS-NSF 63, SIAM (1992), §3.1, Theorem 3.6, p. 29 (not read; unverified).
