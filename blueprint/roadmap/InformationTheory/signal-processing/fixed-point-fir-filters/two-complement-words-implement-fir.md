# Two Complement Words Implement FIR

For `1 ≤ w` and `q < w`, two's-complement words implement the fixed-point FIR filter at scale
`2⁻q`:
signed decoding is a range bijection, wrapped arithmetic and signed flags refine
integer arithmetic, and sign-extended wide multiplication followed by safe bias
addition and arithmetic shifting implements half-up rounding. The decoded states
agree at every clean prefix, and fresh overflow detects either an out-of-range
rounded product or an out-of-range running sum. After overflow, integer saturation
and word wrapping need not agree. With coefficient and input decoding errors at
most half a grid step, a clean output satisfies `fixed_point_fir_error_bound`.

## Sources

- ATLAS, "Two's-complement words implement the fixed-point FIR filter"; D. A. Patterson and J. L. Hennessy, *Computer Organization and Design: The Hardware/Software Interface*, 5th ed., Morgan Kaufmann, 2014, Chapter 3; A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, 3rd ed., Pearson, 2010, Chapter 6. This declaration records a planned result.
