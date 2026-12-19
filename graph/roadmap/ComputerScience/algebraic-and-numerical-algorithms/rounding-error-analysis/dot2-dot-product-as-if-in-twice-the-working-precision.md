# Dot2: dot product as if in twice the working precision

In IEEE 754 binary floating-point arithmetic with working precision $p$, relative rounding error unit $\mathrm{eps} = 2^{-p}$, underflow unit $\mathrm{eta}$ (the smallest positive subnormal number), rounding to nearest and no overflow, let $x_i, y_i$, $1 \le i \le n$, be floating-point numbers. Algorithm Dot2 computes
$[p, s] = \mathrm{TwoProduct}(x_1, y_1)$ and, for $i = 2, \dots, n$, $[h, r] = \mathrm{TwoProduct}(x_i, y_i)$,
$[p, q] = \mathrm{TwoSum}(p, h)$ and $s = \mathrm{fl}(s + (q + r))$, and returns $\mathrm{res} = \mathrm{fl}(p + s)$. Here TwoProduct is
Dekker's error-free product by Veltkamp splitting. Suppose $n\,\mathrm{eps} < 1$ and let $\gamma_k = k\,\mathrm{eps}/(1 - k\,\mathrm{eps})$. If no
underflow occurs,

$$
\lvert \mathrm{res} - x^{\mathsf T} y \rvert \le \mathrm{eps}\,\lvert x^{\mathsf T} y \rvert + \gamma_n^2 \lvert x^{\mathsf T} \rvert \lvert y \rvert,
$$

and in the presence of underflow the right-hand side gains $5n\,\mathrm{eta}$.

## Depends on

- [The constant $\gamma_n$ of rounding error analysis](gamma.md)
- [Error-free transformation of a sum (TwoSum, FastTwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)
- [Dekker's error-free product without a fused multiply-add](../floating-point-rounding/dekker-two-product.md)

## Proof depends on

- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, "Accurate Sum and Dot Product", *SIAM J. Sci. Comput.* 26(6):1955–1988, 2005, Algorithm 5.3 (Dot2), p. 18, and Proposition 5.5, eq. (5.6), p. 20, with Algorithm 3.3 (TwoProduct) and
  Theorem 3.4, eqs. (3.3)–(3.4), pp. 7–8. <https://www.tuhh.de/ti3/paper/rump/OgRuOi05.pdf>
