# Binary64 fused multiply-add rounds the exact result once in the normal range

Let $a$, $b$ and $c$ be finite binary64 values, with any encoding including subnormals and signed zeros, representing rationals $x$, $y$ and $z$. If $2^{-1022} \le |x y + z| \le (2^{53} - 1)\,2^{971}$, then the binary64 fused multiply-add of $a$, $b$ and $c$, under the rounding attribute roundTiesToEven, represents $\mathrm{fl}_{53}(x y + z)$, the rounding of the exact value $x y + z$ to 53 significant bits, to nearest with ties to even. In particular the product $x y$ is not rounded separately.

The bounds are the smallest normal and the largest finite binary64 numbers. Subnormal or overflowing results, infinities, NaNs and other rounding modes are outside the statement. It is a statement about one operation: error bounds for sums, dot products or factorizations evaluated without fused multiply-add do not cover code that contracts operations into it.

Here the fused operation is the fusedMultiplyAdd operation of IEEE 754 with a binary64 destination, which rounds the exact value $x y + z$ once; roundTiesToEven is the standard's default rounding attribute for binary formats.

## Depends on

- [Round to nearest, ties to even](../fl.md)

## Proof depends on

- [Round to nearest, ties to even](../fl.md)

By its definition the operation rounds the exact value $x y + z$ once to binary64. The normal-range bounds exclude subnormal and overflowing results and special values, and between the smallest normal and the largest finite binary64 numbers the binary64 numbers are exactly the numbers with 53 significant bits, so rounding to the nearest of them with ties to even is $\mathrm{fl}_{53}$.

## Background

- [Binary64 addition rounds the exact sum in the normal range](../../../not-yet-classified/float-model/to-rat-add.md) and [binary64 multiplication rounds the exact product in the normal range](../../../not-yet-classified/float-model/to-rat-mul.md): the separately rounded operations.
- [Error-free transformation of a product via fused multiply-add](../error-free-transformation-of-a-product-via-fused-multiply-ad.md): a use of single rounding, stated in the bounded-format rounding model rather than for the binary64 operation.

## Sources

- IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*, <https://doi.org/10.1109/IEEESTD.2019.8766229>: §5.4.1, "The operation fusedMultiplyAdd(x, y, z) computes (x×y)+z as if with unbounded range and precision, rounding only once to the destination format.", and "fusedMultiplyAdd differs from a multiplication operation followed by an addition operation"; §3.3 and its Table 3.2, the binary64 parameters $p = 53$, $e_{\max} = +1023$ and $e_{\min} = 1 - e_{\max}$, with "The smallest positive normal floating-point number is $b^{e_{\min}}$ and the largest is $b^{e_{\max}} \times (b - b^{1-p})$"; §4.3.1, roundTiesToEven, "the floating-point number nearest to the infinitely precise result shall be delivered; if the two nearest floating-point numbers bracketing an unrepresentable infinitely precise result are equally near, the one with an even least significant digit shall be delivered"; and §4.3.3, "The roundTiesToEven rounding-direction attribute shall be the default rounding-direction attribute for results in binary formats."
