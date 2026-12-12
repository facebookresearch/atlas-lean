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

Take an integer $K\ge 3$. Start with $(b,v_1)=\mathrm{TwoProduct}(x_1,y_1)$. For $i=2,\ldots,n$,
compute $(h,v_i)=\mathrm{TwoProduct}(x_i,y_i)$ and $(b,v_{n+i-1})=\mathrm{TwoSum}(b,h)$.
Put $v_{2n}=b$. TwoProduct uses Dekker's algorithm with Veltkamp splitting.
Apply $K-2$ passes of VecSum to $v$: each pass sets $(v_i,v_{i-1})=\mathrm{TwoSum}(v_i,v_{i-1})$
for $i=2,\ldots,2n$ in order. Sum the first $2n-1$ entries recursively and round the
addition of the last entry to obtain $r$.

Use round-to-nearest with gradual underflow at each rounded operation. Here $\eta$ is the least positive subnormal number.

## Expansion

The proof must bound any loss in the product residual when underflow is allowed.

## Depends on

- [Binary floating-point numbers](../floating-point-rounding/is-float.md)
- [Floating-point numbers of a bounded format](../floating-point-rounding/is-float-in.md)
- [Rounding to nearest](../floating-point-rounding/fl.md)
- [Rounding with gradual underflow](../floating-point-rounding/fl-in.md)
- [Unit roundoff](rounded-summation-error-bound/unit-roundoff.md)
- [The rounding error constant $\gamma_k$](gamma.md)

## Proof depends on

- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)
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
  Algorithm 4.3 (VecSum) on p. 11, Algorithm 4.8 (SumK) on p. 15, Algorithm 5.10 (DotK) on p. 23, and Proposition 5.11, p. 24, with Theorem 3.4, p. 8.
