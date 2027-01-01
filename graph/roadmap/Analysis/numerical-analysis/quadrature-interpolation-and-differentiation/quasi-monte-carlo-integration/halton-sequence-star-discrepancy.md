# Star discrepancy of the Halton sequence

Let $d\ge2$, let $b_1,\ldots,b_d\ge2$ be pairwise coprime integers and let $n\ge1$. The first $n$ points of the [Halton sequence](halton-sequence.md) in the bases $b_1,\ldots,b_d$ have [star discrepancy](star-discrepancy.md) $D_n^*$ with

$$
nD_n^*\le\frac1{d!}\prod_{j=1}^d\left(\frac{\lfloor b_j/2\rfloor\log n}{\log b_j}+d\right)+\sum_{k=0}^{d-1}\frac{b_{k+1}}{k!}\prod_{j=1}^k\left(\frac{\lfloor b_j/2\rfloor\log n}{\log b_j}+k\right),
$$

where an empty product is $1$. In particular, for fixed bases, $D_n^*=O(n^{-1}(\log n)^d)$ as $n\to\infty$, so the Halton sequence in pairwise coprime bases is a low-discrepancy sequence. For the first $d$ primes $b_j=p_j$ this is the bound for the usual Halton sequence.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Star discrepancy](star-discrepancy.md)

## Proof depends on

- [Counting Halton points in boxes aligned with the bases](halton-points-in-boxes-with-rational-corners.md)
- [Signed splitting of an anchored box](signed-splitting-of-an-anchored-box.md)
- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md)
- [A weighted sum over products of powers below a bound](weighted-sum-over-products-of-powers.md)

## Related topics

- [Star discrepancy of the van der Corput sequence](van-der-corput-sequence-star-discrepancy.md): the case of dimension one.

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, proof of Theorem 1(i), pp. 4–5, with the bound (7) proved in the Appendix; §6, p. 14, for the variant with $\lfloor b_j/2\rfloor$ in the leading term and no correction for an even base.
- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, author version <https://arxiv.org/abs/1506.03764v1>: §4.2, Theorem 48, p. 52 (not read; unverified).
