# Forward error of recursive summation with gradual underflow

Let $p,n \ge 1$ and $q_{\min} \le q_{\max}$ be integers. Take
$a_1,\ldots,a_n$ in the binary format of real numbers $m 2^e$ with
integers $m,e$, $|m| < 2^p$ and $q_{\min} \le e \le q_{\max}$.
Write $\mathrm{fl}_{p,q_{\min}}$ for rounding to nearest with ties to even
at precision $p$. The spacing stays at $2^{q_{\min}}$ below the smallest
positive normal number $2^{q_{\min}+p-1}$ in magnitude, and zero rounds
to zero. Each addition tests for overflow after rounding.

Put $\varepsilon=2^{-p}$. Assume $(n-1)\varepsilon < 1$, equivalently
$n\le 2^p$, and set $\gamma_k=k\varepsilon/(1-k\varepsilon)$ for
integers $0\le k\le n-1$.

For each permutation $\sigma$ of $1,\ldots,n$, form

$$
s_1=a_{\sigma(1)},\qquad
s_j=\mathrm{fl}_{p,q_{\min}}(s_{j-1}+a_{\sigma(j)})\quad (2\le j\le n).
$$

If no addition in this order overflows, meaning that
$|s_j|\le (2^p-1)2^{q_{\max}}$ for every $2\le j\le n$, then

$$
\left|s_n-\sum_{i=1}^n a_i\right|
\le \gamma_{n-1}\sum_{i=1}^n |a_i|.
$$

Summands and partial sums may be subnormal. The bound applies separately
to each such ordering and allows different rounded results. For $n=1$
there is no addition and $\gamma_0=0$.

## Expansion

- Verify the exact range $(n-1)\varepsilon < 1$, including $n=2^p$.
- Check the least exponent, tie rule and treatment of subnormal results
  against the intended gradual-underflow model. Verify the estimate with
  both exponent bounds in force, including orders in which an addition
  produces a subnormal partial sum.

## Depends on

- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest with gradual underflow](../floating-point-rounding/fl-in.md)
- [Rounding an exact result](../floating-point-rounding/round-result.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_k$](gamma.md)

## Proof depends on

- [Relative error of one addition with gradual underflow](relative-error-of-one-addition.md)
- [Accumulation of local errors from an exact first term](summation-from-an-exact-first-term.md)

## Related topics

- [Error bound for rounded sequential summation](rounded-summation-error-bound/rsum-abs-sub-le.md)
  starts the accumulation at zero and rounds $n$ times, with unbounded exponents and real inputs.

## Sources

This estimate for the stated rounding model is derived here.

- Reference for checking the proposed bound and its hypotheses: T. Ogita, S. M. Rump and S. Oishi,
  [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2 (not read; unverified).
