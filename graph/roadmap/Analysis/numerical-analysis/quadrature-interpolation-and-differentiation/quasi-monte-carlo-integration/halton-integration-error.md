# Integration error of the Halton sequence

Let $d\ge1$, let $b_1,\ldots,b_d\ge2$ be pairwise coprime integers and let $x_1,x_2,\ldots$ be the [Halton sequence](halton-sequence.md) in these bases. There is a constant $C$, which depends only on $b_1,\ldots,b_d$, such that for every Riemann integrable $f:[0,1]^d\to\mathbb R$ of finite Hardy–Krause variation $V_{\mathrm{HK}}(f)$ and every $n\ge2$

$$
\left|\frac1n\sum_{i=1}^nf(x_i)-\int_{[0,1]^d}f(x)\,dx\right|\le C\,\frac{(\log n)^d}n\,V_{\mathrm{HK}}(f).
$$

## Depends on

- [Halton sequence](halton-sequence.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md): the definition of the Hardy–Krause variation.

## Proof depends on

- [Star discrepancy of the Halton sequence](halton-sequence-star-discrepancy.md), for $d\ge2$
- [Star discrepancy of the van der Corput sequence](van-der-corput-sequence-star-discrepancy.md), for $d=1$
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md)

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Example 2.4, pp. 141–142, for the first $d$ primes.
