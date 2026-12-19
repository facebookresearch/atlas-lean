# Integration error for the prime-base Halton rule

For each integer $d\ge1$ there is a constant $C_d>0$ depending only on $d$ with the following property. Let $x_i$, $i\ge1$, be the Halton sequence in the first $d$ prime bases, starting with the origin. Let $f:[0,1]^d\to\mathbb R$ have finite Hardy–Krause variation $V_{\mathrm{HK}}(f)$ anchored at the all-ones corner. For every integer $n\ge2$,

$$
\left|\frac1n\sum_{i=1}^n f(x_i)-\int_{[0,1]^d}f(x)\,dx\right|
\le C_d\,\frac{(\log n)^d}{n}\,V_{\mathrm{HK}}(f).
$$

Thus for fixed $d$ and $f$ the error is $O((\log n)^d/n)$ as $n\to\infty$, with natural logarithms.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Hardy–Krause variation anchored at one](hardy-krause-variation-at-one.md)

## Proof depends on

- [Riemann integrability under bounded Hardy–Krause variation](hardy-krause-riemann-integrable.md)
- [Atanassov’s star discrepancy bound for Halton sequences](atanassov-halton-bound.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md)

## Sources

- J. Dick, F. Y. Kuo and I. H. Sloan, [*High-dimensional integration: The quasi-Monte Carlo way*](https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf), Acta Numer. 22 (2013), §2.3, Example 2.4, pp. 141–142, and §3.5, (3.15)–(3.16), p. 176.
- H. Niederreiter, [*Random Number Generation and Quasi-Monte Carlo Methods*](https://doi.org/10.1137/1.9781611970081), CBMS-NSF 63, SIAM (1992), §3.1, p. 32 (not read; unverified).
