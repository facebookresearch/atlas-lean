# Binary32 multiplication rounds the exact product in the normal range

Let $a$ and $b$ be finite binary32 values, with any encoding including subnormals and signed zeros, representing rationals $x$ and $y$. If $2^{-126} \le |x y| \le (2^{24} - 1)\,2^{104}$, then the binary32 product $a b$, under the rounding attribute roundTiesToEven, represents $\mathrm{fl}_{24}(x y)$, the rounding of $x y$ to 24 significant bits, to nearest with ties to even.

The bounds are the smallest normal and the largest finite binary32 numbers. Subnormal or overflowing results, infinities, NaNs and other rounding modes are outside the statement.

Here multiplication is the multiplication operation of IEEE 754 with a binary32 destination, which rounds the exact product $x y$ once; roundTiesToEven is the standard's default rounding attribute for binary formats.

## Depends on

- [Round to nearest, ties to even](../fl.md)

## Proof depends on

- [Round to nearest, ties to even](../fl.md)

By the standard, the operation rounds the exact product $x y$ once to binary32. The normal-range bounds exclude subnormal and overflowing results and special values, and between the smallest normal and the largest finite binary32 numbers the binary32 numbers are exactly the numbers with 24 significant bits, so rounding to the nearest of them with ties to even is $\mathrm{fl}_{24}$.

## Background

- [Binary64 multiplication rounds the exact product in the normal range](../../../not-yet-classified/float-model/to-rat-mul.md): the corresponding statement for binary64.

## Sources

- IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*, <https://doi.org/10.1109/IEEESTD.2019.8766229>: §5.4.1, "The operation multiplication(x, y) computes x×y."; §5.1, "each of the computational operations specified by this standard that returns a numeric result shall be performed as if it first produced an intermediate result correct to infinite precision and with unbounded range, and then rounded that intermediate result, if necessary, to fit in the destination’s format"; §3.3 and its Table 3.2, the binary32 parameters $p = 24$, $e_{\max} = +127$ and $e_{\min} = 1 - e_{\max}$, with "The smallest positive normal floating-point number is $b^{e_{\min}}$ and the largest is $b^{e_{\max}} \times (b - b^{1-p})$"; §4.3.1, roundTiesToEven, "the floating-point number nearest to the infinitely precise result shall be delivered; if the two nearest floating-point numbers bracketing an unrepresentable infinitely precise result are equally near, the one with an even least significant digit shall be delivered"; and §4.3.3, "The roundTiesToEven rounding-direction attribute shall be the default rounding-direction attribute for results in binary formats."
