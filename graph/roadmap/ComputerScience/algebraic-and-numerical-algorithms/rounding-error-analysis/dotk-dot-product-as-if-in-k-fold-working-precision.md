# DotK: dot product as if in K-fold working precision

In IEEE 754 binary floating-point arithmetic with working precision $p$, relative rounding error unit $\mathrm{eps} = 2^{-p}$, underflow unit $\mathrm{eta}$ (the smallest positive subnormal number), rounding to nearest and no overflow, let $x_i, y_i$, $1 \le i \le n$, be floating-point numbers and let $K \ge 3$.

- VecSum transforms a vector $p$ in place by $[p_i, p_{i-1}] = \mathrm{TwoSum}(p_i, p_{i-1})$ for $i = 2, \dots, n$.
- $\mathrm{SumK}(p, K)$ applies VecSum $K - 1$ times and returns $\mathrm{fl}\bigl((\sum_{i=1}^{n-1} p_i) + p_n\bigr)$.
- DotK computes $[p, r_1] = \mathrm{TwoProduct}(x_1, y_1)$ and, for $i = 2, \dots, n$, $[h, r_i] = \mathrm{TwoProduct}(x_i, y_i)$ and
  $[p, r_{n+i-1}] = \mathrm{TwoSum}(p, h)$, then sets $r_{2n} = p$ and returns $\mathrm{res} = \mathrm{SumK}(r, K - 1)$.

TwoProduct is Dekker's error-free product by Veltkamp splitting. Suppose $8n\,\mathrm{eps} \le 1$ and let
$\gamma_k = k\,\mathrm{eps}/(1 - k\,\mathrm{eps})$. If no underflow occurs,

$$
\lvert \mathrm{res} - x^{\mathsf T} y \rvert \le (\mathrm{eps} + 2\gamma_{4n-2}^2)\,\lvert x^{\mathsf T} y \rvert + \gamma_{4n-2}^K \lvert x^{\mathsf T} \rvert \lvert y \rvert,
$$

and in the presence of underflow the right-hand side gains $5n\,\mathrm{eta}$.

## Depends on

- [The constant $\gamma_n$ of rounding error analysis](gamma.md)
- [Error-free transformation of a sum (TwoSum, FastTwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)
- [Dekker's error-free product without a fused multiply-add](../floating-point-rounding/dekker-two-product.md)

## Proof depends on

- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, "Accurate Sum and Dot Product", *SIAM J. Sci. Comput.* 26(6):1955–1988, 2005, Algorithm 4.3 (VecSum) on p. 11, Algorithm 4.8 (SumK) on p. 15, Algorithm 5.10 (DotK) on p. 23, and
  Proposition 5.11, p. 24, with Theorem 3.4, p. 8. <https://www.tuhh.de/ti3/paper/rump/OgRuOi05.pdf>
