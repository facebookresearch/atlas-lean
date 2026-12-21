# Binary32 multiplication rounds the exact product in the normal range

Let $a$ and $b$ be finite binary32 values, with any encoding including subnormals and signed zeros, representing rationals $x$ and $y$. If $2^{-126} \le |x y| \le (2^{24} - 1)\,2^{104}$, then the binary32 product $a b$, under the rounding-direction attribute for rounding to nearest with ties to even, represents $\mathrm{fl}_{24}(x y)$, the rounding of $x y$ to 24 significant bits, to nearest with ties to even.

The bounds are the smallest normal and the largest finite binary32 numbers. Subnormal or overflowing results, infinities, NaNs and other rounding modes are outside the statement.

Here multiplication is the multiplication of IEEE 754 with a binary32 destination. Boldo, Jeannerod, Melquiond and Muller state that the standard makes addition, subtraction, multiplication and division correctly rounded, each returning its exact result rounded once, with rounding to nearest, ties to even, as the default rounding-direction attribute (Section 2.1) (not read; unverified).

## Depends on

- [Round to nearest, ties to even](../fl.md)

## Proof depends on

- [Round to nearest, ties to even](../fl.md)

## Background

- [Binary64 multiplication rounds the exact product in the normal range](../../float-model/to-rat-mul.md): the corresponding statement for binary64.
- [IEEE operations agree with rounding in the normal range](../ieee-operations-agree-with-rounding-in-the-normal-range.md): the statement for $+$, $-$, $\times$ and $\div$ in any binary format, rounding to nearest with ties to even, of which this page is the case of multiplication in binary32.

## Sources

- S. Boldo, C.-P. Jeannerod, G. Melquiond and J.-M. Muller, *Floating-point arithmetic*, Acta Numerica 32 (2023), 203–290, Section 2.1, Section 2 after Definition 2.1, and Tables 2.1 and 2.2 (not read; unverified). <https://doi.org/10.1017/s0962492922000101>
- IEEE Standard for Floating-Point Arithmetic, IEEE Std 754-2019, binary32 format (not read; unverified). <https://doi.org/10.1109/IEEESTD.2019.8766229>
