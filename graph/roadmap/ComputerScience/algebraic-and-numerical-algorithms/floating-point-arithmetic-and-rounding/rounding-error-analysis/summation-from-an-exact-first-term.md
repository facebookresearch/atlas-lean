# Accumulation of local errors from an exact first term

Let $p,n \ge 1$ be integers, $\varepsilon=2^{-p}$ and
$(n-1)\varepsilon < 1$. For integers $0\le k\le n-1$, put
$\gamma_k=k\varepsilon/(1-k\varepsilon)$.

Let $b_1,\ldots,b_n$ and $s_1,\ldots,s_n$ be real numbers. Assume
$s_1=b_1$ and, for every $2\le j\le n$,

$$
|s_j-(s_{j-1}+b_j)|\le\varepsilon |s_{j-1}+b_j|.
$$

Then for every $1\le j\le n$,

$$
\left|s_j-\sum_{i=1}^j b_i\right|
\le \gamma_{j-1}\sum_{i=1}^j |b_i|.
$$

For $n=1$ there are no local error conditions and the bound is zero.
The range includes $n=2^p$, where $\gamma_{n-1}=2^p-1$.

## Expansion

Verify the induction with $j-1$ local errors for a prefix of length $j$,
including zero partial sums. Check the last denominator at $n=2^p$,
where $n\varepsilon=1$.

## Depends on

- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_k$](gamma.md)

## Proof depends on

- [Nonnegativity of $\gamma_k$](gamma-nonneg.md)
- [Growth of $\gamma$ by one rounding](gamma-step.md)

## Sources

This implication from the local error bounds is derived here.

- Reference for checking the proposed bound and its hypotheses: T. Ogita, S. M. Rump and S. Oishi,
  [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2 (not read; unverified).
