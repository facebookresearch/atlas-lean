# Forward error of recursive summation with gradual underflow

The target is a forward error bound for a sum accumulated in any order, even when a summand
or a partial sum is subnormal. Let $p \ge 1$ and $n \ge 1$ be integers. Consider a binary format
with $p$ significant bits, rounding to nearest and gradual underflow. Write $\mathrm{fl}$ for
this rounding and let $a_1,\ldots,a_n$ be numbers in the format. Put $\varepsilon=2^{-p}$.
In the proposed range $(n-1)\varepsilon<1$, set $\gamma_k=k\varepsilon/(1-k\varepsilon)$
for $0\le k\le n-1$.

For a permutation $\sigma$ of $1,\ldots,n$, form the partial sums

$$
s_1=a_{\sigma(1)},\qquad
s_j=\mathrm{fl}(s_{j-1}+a_{\sigma(j)})\quad (2\le j\le n).
$$

Assuming no addition overflows, does the following estimate hold for every such $\sigma$
throughout the range $(n-1)\varepsilon<1$?

$$
\left|s_n-\sum_{i=1}^n a_i\right|
\le \gamma_{n-1}\sum_{i=1}^n |a_i|.
$$

The target concerns each ordering separately, not equality of the rounded results. For $n=1$
there is no addition and $\gamma_0=0$.

## Expansion

- The exact range $(n-1)\varepsilon<1$ needs verification, including the endpoint $n=2^p$.
- The gradual-underflow model needs a precise least exponent, tie rule and treatment of
  subnormal results. The estimate needs verification in this model, including additions
  that produce subnormal partial sums, without assuming unbounded exponents.

## Depends on

- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest with gradual underflow](../floating-point-rounding/fl-in.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_k$](gamma.md)

## Proof depends on

- [Round to nearest integer](../floating-point-rounding/abs-rne-sub-le.md)
- [The relative error bound for unbounded exponents](../floating-point-rounding/abs-fl-sub-le.md)
- [Nonnegativity of $\gamma_k$](gamma-nonneg.md)
- [Growth of $\gamma$ by one rounding](gamma-step.md)

## Related topics

- [Error bound for rounded sequential summation](rounded-summation-error-bound/rsum-abs-sub-le.md)
  starts the accumulation at zero and rounds $n$ times, with unbounded exponents and real inputs.

## Sources

- Reference for checking the proposed bound and its hypotheses: T. Ogita, S. M. Rump and S. Oishi,
  [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2 (not read; unverified).
