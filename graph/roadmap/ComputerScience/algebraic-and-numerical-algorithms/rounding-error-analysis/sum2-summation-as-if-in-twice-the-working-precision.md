# Sum2: summation as if in twice the working precision

In IEEE 754 binary floating-point arithmetic with working precision $p$, relative rounding error unit $\mathrm{eps} = 2^{-p}$, underflow unit $\mathrm{eta}$ (the smallest positive subnormal number), rounding to nearest and no overflow, let $p_1, \dots, p_n$ be floating-point numbers. Algorithm Sum2 applies TwoSum along the vector,
$[p_i, p_{i-1}] = \mathrm{TwoSum}(p_i, p_{i-1})$ for $i = 2, \dots, n$, and returns
$\mathrm{res} = \mathrm{fl}\bigl((\sum_{i=1}^{n-1} p_i) + p_n\bigr)$, the first sum computed by recursive summation. Let $s = \sum_i p_i$ and
$S = \sum_i \lvert p_i \rvert$ for the input values, and suppose $n\,\mathrm{eps} < 1$. Then, also in the presence of underflow,

$$
\lvert \mathrm{res} - s \rvert \le \mathrm{eps}\,\lvert s \rvert + \gamma_{n-1}^2 S, \qquad \gamma_k = \frac{k\,\mathrm{eps}}{1 - k\,\mathrm{eps}}.
$$

## Depends on

- [The constant $\gamma_n$ of rounding error analysis](gamma.md)
- [Error-free transformation of a sum (TwoSum, FastTwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)

## Proof depends on

- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, "Accurate Sum and Dot Product", *SIAM J. Sci. Comput.* 26(6):1955–1988, 2005, Algorithm 4.4 (Sum2) on p. 11 and Proposition 4.5, eq. (4.8), p. 12, with Algorithm 3.1 (TwoSum) and
  Theorem 3.4, pp. 7–8. <https://www.tuhh.de/ti3/paper/rump/OgRuOi05.pdf>
