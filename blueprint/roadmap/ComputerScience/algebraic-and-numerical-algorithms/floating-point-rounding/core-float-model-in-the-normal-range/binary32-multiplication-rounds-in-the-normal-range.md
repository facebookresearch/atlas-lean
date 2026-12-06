# Binary32 multiplication rounds the exact product in the normal range

Let $a$ and $b$ be finite binary32 values, with any encoding including subnormals and signed zeros, representing rationals $x$ and $y$. If $2^{-126} \le |x y| \le (2^{24} - 1)\,2^{104}$, then the binary32 product $a b$, under the rounding-direction attribute roundTiesToEven, represents $\mathrm{fl}_{24}(x y)$, the rounding of $x y$ to 24 significant bits, to nearest with ties to even.

The bounds are the smallest normal and the largest finite binary32 numbers. Subnormal or overflowing results, infinities, NaNs and other rounding modes are outside the statement.

Here multiplication is the multiplication of IEEE 754 with a binary32 destination, which IEEE 754 requires to be correctly rounded: it returns the exact product $x y$ rounded once. Round to nearest with ties to even, the attribute roundTiesToEven, is the standard's default rounding.

## Depends on

- [Round to nearest, ties to even](../fl.md)

## Proof depends on

- [Round to nearest, ties to even](../fl.md)

By the standard, the operation rounds the exact product $x y$ once to binary32. The normal-range bounds exclude subnormal and overflowing results and special values, and between the smallest normal and the largest finite binary32 numbers the binary32 numbers are exactly the numbers with at most 24 significant bits, so rounding to the nearest of them with ties to even is $\mathrm{fl}_{24}$.

## Background

- [Binary64 multiplication rounds the exact product in the normal range](../../../not-yet-classified/float-model/to-rat-mul.md): the corresponding statement for binary64.
- [IEEE operations agree with rounding in the normal range](../ieee-operations-agree-with-rounding-in-the-normal-range.md): the statement for $+$, $-$, $\times$ and $\div$ in a binary format and rounding mode, of which this page is the case of binary32 multiplication with ties to even.

## Sources

- S. Boldo, C.-P. Jeannerod, G. Melquiond and J.-M. Muller, "Floating-point arithmetic", Acta Numerica 32 (2023), 203–290, <https://doi.org/10.1017/s0962492922000101>: Section 2.1, "IEEE-754 requires correct rounding of the four arithmetic operations", "round to nearest, ties-to-even: $\mathrm{RN}_e(t)$ is the one of these two FP numbers whose integral significand is even" and "The default rounding function in the IEEE-754 Standard is $\mathrm{RN}_e(t)$"; Section 2, Definition 2.1, "We say that a nonzero number $x \in \mathbb F$ is a normal number if $|x| \ge \beta^{e_{\min}}$", Table 2.1, the binary32 parameters $p = 24$, $e_{\max} = +127$ and $e_{\min} = -126$, and Table 2.2, in which "$2^{e_{\min}}$ is the smallest positive normal FP number, and $\Omega$ is the largest finite FP number", with $\Omega = 2^{e_{\max}}(2 - 2^{-p+1})$.
- D. Goldberg, "What every computer scientist should know about floating-point arithmetic", ACM Computing Surveys 23(1) (1991), 5–48, <https://doi.org/10.1145/103162.103163>: Section "The IEEE Standard", "Operations", "The IEEE standard requires that the result of addition, subtraction, multiplication and division be exactly rounded. That is, the result must be computed exactly and then rounded to the nearest floating-point number (using round to even)."
- IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*, <https://doi.org/10.1109/IEEESTD.2019.8766229>: the standard whose formats and operations Boldo, Jeannerod, Melquiond and Muller describe.
