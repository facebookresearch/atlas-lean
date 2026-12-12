# Forward error of Sum2

Let $a_1,\ldots,a_n$ be binary floating-point numbers and let $s=\sum_{i=1}^n a_i$ be their
exact sum. Write $r$ for the output of Sum2, which runs TwoSum successively through the summands.
Use precision $p$ with rounding to nearest and no overflow. Set $\varepsilon=2^{-p}$ and
$\gamma_k=k\varepsilon/(1-k\varepsilon)$ for $k\varepsilon<1$.

For $n\ge 1$ and $n\varepsilon<1$, the error bound sought, including when underflow occurs, is

$$
|r-s|\le \varepsilon |s|+\gamma_{n-1}^2\sum_{i=1}^n |a_i|.
$$

For a single input, return it. Otherwise initialize $b_i=a_i$. For $i=2,\ldots,n$ set
$(b_i,b_{i-1})=\mathrm{TwoSum}(b_i,b_{i-1})$, putting the rounded sum first and the residual second.
Sum $b_1,\ldots,b_{n-1}$ from left to right and round the addition of $b_n$ to that result.

Use round-to-nearest with gradual underflow at each rounded operation.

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
- [Forward error of recursive summation with gradual underflow](recursive-summation-with-gradual-underflow.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf),
  SIAM J. Sci. Comput. 26(6):1955–1988, 2005, DOI 10.1137/030601818, Sec. 1.2 and Sec. 2;
  Algorithm 4.4 and Proposition 4.5 (Sum2) (not read; unverified).
  Algorithm 4.4 (Sum2) on p. 11 and Proposition 4.5, eq. (4.8), p. 12, with Algorithm 3.1 (TwoSum) and Theorem 3.4, pp. 7–8.
