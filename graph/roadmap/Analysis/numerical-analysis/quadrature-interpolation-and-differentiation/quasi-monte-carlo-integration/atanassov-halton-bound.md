# Atanassov’s star discrepancy bound for Halton sequences

Let $d\ge1$ be an integer and let $b_1,\ldots,b_d\ge2$ be pairwise coprime integers. Write $D_n^*$ for the normalized star discrepancy of the first $n$ Halton points in these bases, including the origin. For every integer $n\ge1$,

$$
nD_n^*\le
\frac1{d!}\prod_{j=1}^d\left(\frac{\lfloor b_j/2\rfloor\log n}{\log b_j}+d\right)
+\sum_{k=0}^{d-1}\frac{b_{k+1}}{k!}\prod_{j=1}^k
\left(\frac{\lfloor b_j/2\rfloor\log n}{\log b_j}+k\right).
$$

The empty product is one and logarithms are natural. This form uses the floor also for an even base. For fixed bases the sequence has low discrepancy: $D_n^*=O((\log n)^d/n)$ as $n\to\infty$. The prime-base version takes $b_j$ to be the $j$th prime.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Star discrepancy and uniform distribution](star-discrepancy.md)

## Proof depends on

- [Niederreiter’s discrepancy bound and the van der Corput case](niederreiter-halton-bound.md) for dimension one.
- [Halton counts in boxes with grid endpoints](halton-grid-box-count.md)
- [Signed splitting of an anchored box](signed-box-splitting.md)
- [Weighted count of tuples of powers below a product bound](weighted-index-count.md)

## Expansion

Separate dimension one from the signed splitting for higher dimensions. For the latter, specify the signed digits, the split at the product threshold and the grouping of the remaining terms by the first partial product above the threshold.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, [*From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules*](https://arxiv.org/pdf/1506.03764v1), Indag. Math. 26 (2015), 760–822, author version v1, §4.2, p. 51 for the rate and p. 52, Theorem 48 for the explicit bound.
- H. Faure and C. Lemieux, [*Low-discrepancy sequences: Atanassov’s methods revisited*](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf), Math. Comput. Simulation 132 (2017), 236–256, in-press version, §1, p. 2 (unnormalized discrepancy, dimension at least two), §2, Theorem 1(i) and (4)–(7), pp. 4–5, Appendix, p. 16, and §6, p. 14 (the floor variant without the even-base correction).
