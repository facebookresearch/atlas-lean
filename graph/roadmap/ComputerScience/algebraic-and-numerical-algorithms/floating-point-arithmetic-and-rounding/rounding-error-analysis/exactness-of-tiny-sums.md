# Exactness of tiny sums with gradual underflow

Let $p \ge 1$ and $q_{\min} \le q_{\max}$ be integers. Let $F$ consist of the
real numbers $m 2^e$ with integers $m,e$ satisfying $|m| < 2^p$ and
$q_{\min} \le e \le q_{\max}$. The smallest positive normal number is
$N=2^{q_{\min}+p-1}$. A nonzero member of $F$ of magnitude below $N$ is
subnormal.

Write $R(0)=0$. For real $t \ne 0$, set

$$
e(t)=\max\{q_{\min},\lfloor\log_2 |t|\rfloor-(p-1)\},\qquad
R(t)=2^{e(t)}\operatorname{rne}(t/2^{e(t)}),
$$

where $\operatorname{rne}$ rounds to the nearest integer, breaking ties
toward the even integer. This is the value before the overflow test.

For $x,y\in F$, if $|x+y| < N$ or $|R(x+y)| < N$, then

$$
R(x+y)=x+y\in F.
$$

This includes exact cancellation. When $p=1$, zero is the only member
of $F$ of magnitude below $N$.

## Expansion

Check the least last-place exponent and the tie rule against the intended
model. Verify exactness for both tests of tininess, including a sum of
normal numbers that produces a subnormal result.

## Depends on

- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest with gradual underflow](../floating-point-rounding/fl-in.md)
- [Nearest-integer rounding with ties to even](../floating-point-rounding/rne.md)

## Proof depends on

- [Round to nearest integer](../floating-point-rounding/abs-rne-sub-le.md)
- [Rounding to the nearest integer is within one half](../floating-point-rounding/abs-rne-sub-le-half.md)

## Sources

This exactness statement is derived here.

- Reference for checking the proposed bound and its hypotheses: T. Ogita, S. M. Rump and S. Oishi,
  [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2 (not read; unverified).
