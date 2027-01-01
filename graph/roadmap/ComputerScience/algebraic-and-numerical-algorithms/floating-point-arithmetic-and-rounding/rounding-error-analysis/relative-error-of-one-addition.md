# Relative error of one addition with gradual underflow

Let $p \ge 1$ and $q_{\min} \le q_{\max}$ be integers. The finite binary
format $F$ consists of all real numbers $m 2^e$ with integers $m,e$,
$|m| < 2^p$ and $q_{\min} \le e \le q_{\max}$. Put $\varepsilon=2^{-p}$.

For $x,y\in F$, let $t=x+y$ be the exact real sum. Write
$z=\mathrm{fl}_{p,q_{\min}}(t)$ for rounding to nearest with ties to even,
using $p$ significant bits and spacing $2^{q_{\min}}$ below the normal
threshold $2^{q_{\min}+p-1}$ in magnitude. Zero rounds to zero.

If the addition does not overflow, meaning $|z|\le (2^p-1)2^{q_{\max}}$,
then

$$
z\in F \quad\text{and}\quad |z-t|\le \varepsilon |t|.
$$

The overflow test takes place after rounding. The inputs and the result
may be subnormal, and the error bound also applies when $t=0$.

## Expansion

Verify the relative bound across the normal threshold and check membership
in the finite format after a significand carry. Also check the case where
the exact sum exceeds the largest finite number but rounds back to it.

## Depends on

- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest with gradual underflow](../floating-point-rounding/fl-in.md)
- [Rounding an exact result](../floating-point-rounding/round-result.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)

## Proof depends on

- [Exactness of tiny sums with gradual underflow](exactness-of-tiny-sums.md)
- [The relative error bound for unbounded exponents](../floating-point-rounding/abs-fl-sub-le.md)
- [Rounding to the nearest integer is within one half](../floating-point-rounding/abs-rne-sub-le-half.md)

## Sources

This one-step bound is derived here.

- Reference for checking the proposed bound and its hypotheses: T. Ogita, S. M. Rump and S. Oishi,
  [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2 (not read; unverified).
