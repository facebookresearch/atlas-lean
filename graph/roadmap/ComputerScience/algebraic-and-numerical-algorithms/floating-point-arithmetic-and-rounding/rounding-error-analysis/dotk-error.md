# Forward error of DotK

For vectors $x$ and $y$ of $n\ge 1$ binary floating-point numbers, set

$$
d=\sum_{i=1}^n x_i y_i,\qquad A=\sum_{i=1}^n |x_i y_i|,
$$

both evaluated exactly. Let $r$ be the output of DotK for an admissible integer fold count
$K$, with rounding to nearest at precision $p$ and no overflow. Put $\varepsilon=2^{-p}$ and
$\gamma_k=k\varepsilon/(1-k\varepsilon)$ for $k\varepsilon<1$.

For $8n\varepsilon\le 1$, the target is

$$
|r-d|\le \bigl(\varepsilon+2\gamma_{4n-2}^2\bigr)|d|
          +\gamma_{4n-2}^{K} A+\Delta.
$$

Without underflow $\Delta=0$. When underflow is allowed, $\Delta=5n\eta$, where $\eta$ is
the underflow unit. The $K$-fold precision comparison concerns this error estimate, not equality
of the result bits with those of a computation at higher precision.

## Expansion

The statement needs a definition of DotK with the admissible range of $K$, the ordered
operations on the products and their residuals, the role of $K$ in the summation, and the final
rounding. It also needs the underflow convention and normalization of $\eta$. Proof prerequisites
include control of the residuals through the summation stages and of any loss in splitting the
products when underflow is allowed. The estimate with $\Delta=0$ alone does not cover such loss.

## Depends on

- [Binary floating-point numbers](../floating-point-rounding/is-float.md)
- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest](../floating-point-rounding/fl.md)
- [Rounding with gradual underflow](../floating-point-rounding/fl-in.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_k$](gamma.md)

## Proof depends on

- [Error-free transformation of a sum (TwoSum)](../floating-point-rounding/error-free-transformation-of-a-sum.md)
- [Product residual via fused multiply-add under an exponent condition](../floating-point-rounding/error-free-transformation-of-a-product-via-fused-multiply-ad.md)
- [Forward error of recursive summation with gradual underflow](recursive-summation-with-gradual-underflow.md)

## Related topics

- [Dekker's error-free product without a fused multiply-add](../floating-point-rounding/dekker-two-product.md)
- [Forward error of Dot2](dot2-error.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2;
  Algorithm 5.10 and Proposition 5.11 (DotK) (not read; unverified).
