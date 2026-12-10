# Binary64 fused multiply-add rounds the exact result once in the normal range

Let $a$, $b$ and $c$ be finite binary64 values, with any encoding including subnormals and signed zeros, representing rationals $x$, $y$ and $z$. If $2^{-1022} \le |x y + z| \le (2^{53} - 1)\,2^{971}$, then the binary64 fused multiply-add of $a$, $b$ and $c$, under the rounding-direction attribute roundTiesToEven, represents $\mathrm{fl}_{53}(x y + z)$, the rounding of the exact value $x y + z$ to 53 significant bits, to nearest with ties to even. In particular the product $x y$ is not rounded separately.

The bounds are the smallest normal and the largest finite binary64 numbers. Subnormal or overflowing results, infinities, NaNs and other rounding modes are outside the statement.

Here the fused operation is the fused multiply-add of IEEE 754 with a binary64 destination, which IEEE 754 requires to be correctly rounded: it returns the exact value $x y + z$ rounded once. Round to nearest with ties to even, the attribute roundTiesToEven, is the standard's default rounding.

## Expansion

Statement prerequisites:

- [Round to nearest, ties to even](../fl.md)

Proof prerequisites:

- [Round to nearest, ties to even](../fl.md)

By its definition the operation rounds the exact value $x y + z$ once to binary64. The normal-range bounds exclude subnormal and overflowing results and special values, and between the smallest normal and the largest finite binary64 numbers the binary64 numbers are exactly the numbers with at most 53 significant bits, so rounding to the nearest of them with ties to even is $\mathrm{fl}_{53}$.

## Background

- [Binary64 addition rounds the exact sum in the normal range](../../../not-yet-classified/float-model/to-rat-add.md) and [binary64 multiplication rounds the exact product in the normal range](../../../not-yet-classified/float-model/to-rat-mul.md): the separately rounded operations.
- [Error-free transformation of a product via fused multiply-add](../error-free-transformation-of-a-product-via-fused-multiply-ad.md): a use of single rounding, stated in the bounded-format rounding model rather than for the binary64 operation.

## Sources

- S. Boldo, C.-P. Jeannerod, G. Melquiond and J.-M. Muller, "Floating-point arithmetic", Acta Numerica 32 (2023), 203–290, <https://doi.org/10.1017/s0962492922000101>: Section 2.1, "IEEE-754 requires correct rounding of the four arithmetic operations, the square root, and the fused multiply-add (FMA) instruction, defined for $a, b, c \in \mathbb F$ as $\mathrm{FMA}(a, b, c) = \circ(ab + c)$" (Equation (2.4)), "round to nearest, ties-to-even: $\mathrm{RN}_e(t)$ is the one of these two FP numbers whose integral significand is even" and "The default rounding function in the IEEE-754 Standard is $\mathrm{RN}_e(t)$"; Section 2, after Definition 2.1, "We say that a nonzero number $x \in \mathbb F$ is a normal number if $|x| \ge \beta^{e_{\min}}$", Table 2.1, the binary64 parameters $p = 53$, $e_{\max} = +1023$ and $e_{\min} = -1022$, and Table 2.2, in which "$2^{e_{\min}}$ is the smallest positive normal FP number, and $\Omega$ is the largest finite FP number", with $\Omega = 2^{e_{\max}}(2 - 2^{-p+1})$.
- IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*, <https://doi.org/10.1109/IEEESTD.2019.8766229>: the standard whose formats and operations Boldo, Jeannerod, Melquiond and Muller describe.
